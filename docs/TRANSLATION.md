# Translation meaning, source hints, and supported scope

The translation target is the whole IL AST obtained by elaborating the
specification files of the [fixed revision](../spectec/REVISION): the 21
`wasm-3.0/*.spectec` files, and the 9 files of each of `wasm-1.0/` and
`wasm-2.0/` (chapters 0 to 9; the binary format, a grammar, is not translated).
The same translator, with the same hint contracts, translates the three
versions; their builtins are in `translator/builtins/` (core and vector parts
shared, one `wasm-VERSION.maude` per version). The translator recursively translates the type declarations, function bodies, rules, and premises of that input
without hardcoding names. It does not delete part of the input IL because a particular Wasm program or test
does not execute it.

Supporting every arbitrary SpecTec specification of any form definable in `ast.ml` is
not a current goal. Backend cleanup must preserve the representations and operations needed to
translate and compute the input IL. A fact that a test did not call something is not by itself a reason to judge it unused.
The declarations, function bodies, and rules of the source are not modified; only explicit translation hints are allowed.

## AST and reference documents

- Actual input structure: [lib/il/ast.ml](../spectec/lib/il/ast.ml).
- Meaning of the IL (formal): [doc/semantics/il/][formal] of the same revision
  (`Step_exp` in `5-reduction.spectec`, etc.). It is **the specification of the IL itself** written in SpecTec,
  not a file of Wasm execution rules.
- Language description: [Language.md][language] of the same revision. Where it differs from the formal, this is noted below.

The semantic reference of the translation is the IL AST and the reduction rules of the formal. The translator does not guess
meaning from AST constructor names alone, and it uses the behavior of the evaluator (`il/eval.ml`) or the interpreter only as supporting evidence.

## Value construction and type constraints

The IL marks for each constructor value whether it is checked (`CaseE (op, e, check)`, `StrE (fs, check)`,
`Checked | Unchecked`). When the formal `Step_exp/INJ` computes an `Unchecked` construction `C e`, it
checks the premise of case `C` on the payload, and if it is false the computation fails (there is no rule
that moves on to the next clause or rule, so it is stuck). The translation follows this meaning
(`def.ml:case_premise_script`, at the IL stage before translation).

- For each computed construction (a construction whose variables are all bound earlier), the case premise is
  instantiated with the payload and inserted before the premise that computes that construction, or after the premises if it is a result or rule output.
  A construction inside an iteration is inserted as an `IterPr` of the same iteration, and an element variable is treated as bound only when its source
  is bound. A case quantifier of such a construction is chosen for each element, as each evaluation chooses it: it becomes an
  iterated quantifier `x*` whose element `x` is a generator of the `IterPr`s that mention it, so an empty iteration checks
  nothing (`def.ml:iterated_quantifier`; Wasm 2.0 `Step_pure/vshiftop` builds `Jnn X N` as an `ishape`, whose case
  quantifier `Jnn` becomes `JNN-1*`). Example: `L-1` of `br` gets
  `_and_((L-1) >= 0, (L-1) <= 4294967295)`.
- A construction that is a relation input, a function argument, or that has an unbound variable is a pattern. In the formal too
  it only matches an existing value and is not checked (`Step_expmatch/INJ-good`). Of the values that come from outside the IL,
  the initial state of `wasm2maude` is built from a module that passed the validator of the official interpreter (`Valid.check_module`),
  and that encoding and the `hint(builtin)` implementations are checked with the official tests.
- A function that contains a check may have no result, so it is declared with `~>`
  (`Prescan.partial_defs`, the same effect as `hint(maude_kind)`).
- If the check of a result or output fails, the failure happens after that clause or rule has already been selected, so it is stuck. Therefore
  the complement of a later clause and the complement of an `ElsePr` rule leave that check out and negate only the original premises,
  and if such an earlier clause overlaps, `[owise]` is not used either. When a construction check inside a premise
  fails, it must also be stuck, but the negation of the premise is then true. So an `ElsePr` rule after such a rule also
  requires those checks, stated on its own inputs (`reld.ml:lower_execution_rule`, Wasm 2.0 `vtestop-false`): with them,
  its complement holds exactly when the earlier rule's other premises fail. Checks that need variables the inputs do
  not bind, and such an earlier DecD clause, are rejected (`Unsupported`).
- `SubE` checks the premises of the target case again (`SUB-INJ`). When the source and target cases have the same
  payload type, quantifiers, and premises (Wasm 1.0/2.0 `instr <: admininstr`, where `admininstr` includes `instr`),
  a source value already satisfies them and nothing is added. Other rechecked `SubE` premises and those of field update
  (`SUB-STR`, `UPD-DOT`), and `StrE` with field premises, are not instantiated and are rejected (`Unsupported`).
- Only instantiated case conditions undergo literal folding (`Def.fold_ground`).
  It evaluates defined numeric and Boolean operations on literals and drops a check that reduces to
  `true`. For example, the byte check `0 <= 0 <= 255` disappears before iteration over a zero-filled
  memory. Operations with undefined results or nonliteral operands remain in the expression.

SpecTec [Language.md][type-premises] describes premises as "invariants not checked when a value is constructed",
and the interpreter (AL) does not check them either. The formal IL checks them, and the translation follows the formal IL.

## Current implementation and unsupported items

- A general list is the prelude `LIST{SpectecTerminal}` (sort `SpectecTerminals`, `nil`, `__`), and
  a list used as a list element is distinguished by `seq(...)`. A separate list sort is selected only by the `maude_sort` hint.
- The Nat, Int, and finite Rat computations and conversions used by the Wasm IL are kept.
  Wasm f32/f64 are handled by the source's `POS/NEG`, `NORM/SUBNORM/INF/NAN` data and builtins.
- IL Real values, conversions, and arithmetic, non-finite Rat values, and some Rat arithmetic, which are not in the current input,
  are not supported. If such input is added, it is explicitly rejected; handling it requires
  reviewing the corresponding AST translation together with the backend meaning.
- The replacement return of a root `UpdE` is kept. `RootP` is also needed to end the recursion of nested updates.
  The IL of the current revision has no `IfE` or `NegPr`.
- An argument or result whose type is fixed by a type parameter (`def $relaxed2(.., syntax X, X, X) : X`)
  is a single value even if X is a list type, so if it is a list it is passed wrapped in `seq(...)` and the result is
  taken out with `unseq` (`term.ml:syntax_parameter_positions`).
- IL nat subtraction and nat/int division are partial operations, and Maude `_-_`, `_/_` produce negative numbers and fractions,
  so if they appear as is they are rejected (`Unsupported`). In the current source, elaboration converts them to int/rat
  before computing.
- **Assumption: a specification does not use a missing result as a branch condition.** A call of a function
  where it has no result (`def $f(0) = 1` and `$f(1)`), or an index out of range, stays an uncomputed term in
  Maude. If such a term is compared (`-- if $f(n) =/= 2`), or a complement (`b =/= true`) or `[owise]` follows
  it, Maude gives `true`/`false` or the next clause, where the formal IL fails. The translation assumes that a
  function that may have no result is only called where it has one, as a well-written specification checks the
  range first (`-- if n < |l|`). The SpecTec tools disagree in this case anyway: the formal IL fails the call,
  `eval.ml` tries the next clause. In Wasm the places where such a call is compared are numeric functions on
  their domain, operators that return a value (`$vunop`, `$cvtop`, ...), and lookups that validation keeps in
  range (`s.EXNS[a]`, `TAGS[x]`). This is an argument, not a proof for all Wasm programs.
- `TheE`, which is not in the current input, and the type value representation of `List1` and `ListN`, which the current translation does not use,
  are not supported. The corresponding backend operations `_!`, `iterList1`,
  `iterListN` are not provided, and an attempt to translate such a form is rejected (`Unsupported`).
  The `ListN` iteration and length check used by the actual input are kept. When extending the input scope,
  add the needed AST translation and backend operations together.
- Generating concrete instances of polymorphic records and generating nested SubE adapters that change the representation are
  not currently provided. Record composition is translated following the field types of the parameterless StructT declaration.
  The type check directly matches the whole record in declaration order, and no general check that allows reordering or adding
  fields of an arbitrary record is generated.
  Actual SubE in Wasm keeps the existing representation. As in the baseline commit, `same_representation` is checked at each `SubE`.
  No separate whole scan for nested conversion is kept.
- In a relation premise, if a variable i that is not bound by any input is used only as the index of a known `xs[i]`,
  i chooses a valid position of xs (`xs[i]` is defined only when i < |xs|):
  `PREFIX E SUFFIX := xs /\ I := |PREFIX|`. Example: `typeuse*[i]` of `Deftype_sub/super`.
  If a conclusion input of a `maude_check` rule is not a pattern (e.g. `typeuse*[j]` of `Heaptype_sub/rec-sub`),
  it is compared with that value after the premises bind the variables.
  An `e?{}` pattern without a constructor is equal to eps or e (e.g. `NULL?` of `Reftype_sub/null`).
- Function arguments (`DefP`/`DefA`) are specialized into per-function definitions before translation
  (`Def.specialize_script`, `Decd.specialize`). For each call `$g(..., def $t, ...)`, a copy `$gt`
  of `$g` is made and the def parameter name in the body is replaced by `$t` (source meaning
  `$g_t(xs) = $g(xs)`, f := t). A higher-order definition that is not called is not output.
  Passing a received function on again (including recursion that passes the same function), a def parameter that takes
  a def parameter, `DefA` outside a DecD call, `DefP` of TypD/RelD/GramD, the
  `builtin`/`maude_kind`/`maude_rule`/`inverse` hints of a higher-order definition, and copy name collisions are
  rejected (`Unsupported`).
- Function clauses are matched in order from the top (SpecTec paper, `reduce_exp_call` in `eval.ml`).
  Maude equations have no order, so a clause that may overlap an earlier clause gets the condition that the earlier clause
  does not match (`decd.ml:complement`). Example: `ceq inv-jsize(N) = inv-isize(N) if N =/= 8
  /\ N =/= 16`. Overlap is decided from the source pattern and the translated head, and types whose constructors do not overlap
  (`Inn`, `Fnn`) do not overlap. If neither of the two heads is an instance of the other,
  or the earlier clause's condition binds variables, it is `Unsupported`, except for the last clause: when a complement
  cannot be stated for it (for example an earlier head with non-ground extra structure, Wasm 2.0
  `$dataidx_instr(MEMORY.INIT x)` before `$dataidx_instr(in)`), it is `[owise]`, which applies exactly when no earlier
  clause does, provided no earlier overlapping clause has case premises; otherwise it is `Unsupported`. One difference
  remains: if an earlier clause's condition is stuck (neither true nor false), the IL keeps the call stuck
  (`Step_exp/MATCH-false` needs `false`), but `[owise]` applies. This is the same as the complement `_=/=_` of two stuck
  terms; the Wasm 1.0–3.0 output has no such clause (its only new `[owise]` follows unconditional clauses).
  A negation already implied by the clause's own condition may be added: it is redundant but not wrong.
  `hint(maude_disjoint)` states that the clauses are pairwise exclusive, so no complement is added; it is used
  where that is proved from the source, for example `$signed_` (`i < 2^(N-1)` against `2^(N-1) <= i`) and
  `$inv_signed_`, and where a complement cannot be stated (`$vcvtop__`).
  An `ElsePr` clause is `[owise]` and must be the last clause (not checked).
- The typecheck of a list alias (`resulttype = valtype*`, `expr = instr*`) is per element. A wrapped
  `seq(v)` is one alias value, and the direct equation applies only to one unwrapped element
  (`V =/= seq(unseq(V))`). Multiple elements are checked by the backend's per-element equation. The three equations
  do not give different results on any term.
- Unsupported forms of the `#` representation: within one family, if the arguments of the same constructor differ by instance in whether they are
  native, it is rejected. A `hint(inverse ...)` of another def that targets a higher-order definition is
  not checked. Concatenation of text values is translated as list concatenation and is not in the current input.
  The wasm2maude encoder decides the `#` positions directly from the Wasm structure, so if the semantics'
  sorts change, it must be fixed together.
- Record fields built by the wasm2maude encoder (the store, host resources, module instances) follow
  the source hints: `wasm2maude/stored.ml` reads the `maude_array`/`maude_map` field hints from the
  SpecTec source of the selected version with the translator's own reader (`Hintd.scan_stored`) and stores
  each value as the translator stores a source value into that field (`term.ml:translate_stored_value`):
  `map-of(L)`, `array-of(L)` or `sized-array(n, empty)` for `0^n`, and the sequence itself without a hint.
  The drivers read record fields through `storedRead`, `storedSize` and `storedList` (exports in index order) of
  `wasm2maude/stored-fields.maude`, which accept a map or a sequence; a harness, which loads only the semantics,
  defines the export sequence itself (`emit.ml:exports_sequence`).
  The source read must be the one the loaded semantics was generated from.
- Unsupported branches remain for AST forms and hint combinations beyond the current input.
  Passing the Wasm specification translation and execution tests is not extended to translation support for arbitrary SpecTec specifications.

## Limits of verification and model checking

Installation and usage are in [ARTIFACT.md](ARTIFACT.md). Hint contracts are
recorded below. PASS, STUCK, and TIMEOUT are distinguished.
Passing the official suite alone does not prove semantic equivalence for all programs.

The initialization and execution wrappers of the model checker are not identified with source steps; heating and
cooling happen inside the rewrite condition of one step and are not states ([state correspondence](#k_heatcool-scope)).
To claim a particular property transferred to the source, the state correspondence, observation points,
the effect of divergence and deadlock in internal steps, and whether the search completed must be checked separately.
No equivalence with the whole current checked formal or completed preservation proof is claimed.

### Import scope (decision, 2026-10-03)

`run`, `modelcheck`, `instantiate`, and `harness` reject a module with imports as
Unsupported (`wasm2maude/emit.ml`). In result accounting it is also counted as Unsupported, not PASS.
`$instantiate` is `maude_assume "Module_ok" "Externaddr_ok"`.

- Reason: executing or model checking a program with imports requires a side that provides the imports.
  For example, the body of `(import "env" "print" (func (param i32)))` is in the host
  and not in the SpecTec specification. Two things are needed: (1) a provider (another Wasm module or a host function
  model) and (2) the type check of what is provided (`Externaddr_ok`). Without (1), translating only (2)
  still does not allow execution, so import support is separate work done together with (1).
- Without imports, omitting the two premises of `$instantiate` leaves the meaning unchanged.
  The `xt_I*` produced by `Module_ok` is empty and `externaddr*` is also `eps`, so
  `(Externaddr_ok: s |- externaddr : xt_I)*` is an empty iteration. This equivalence holds
  only when there are no imports, so the rejection in wasm2maude guarantees that precondition.
  The type check of `Module_ok` is assumed to be guaranteed by the frontend validator.
- When imports are supported later: if the frontend (the linker of the reference interpreter) checks import types
  at the link stage, `Externaddr_ok` can also be kept as an assumption by the same logic as `Module_ok`.
  Then the validation relations under `Externtype_sub` need not be
  translated. In that case, record the assumption that the frontend check and the specification relation are the same.
- The wast harness already works this way. At the planning stage, `Wasm.Match.match_externtype` of the reference interpreter
  checks import types (`wasm2maude/wast_plan.ml`),
  and only the current minimum size condition of memory/table is checked at run time by Maude's `linkImports`
  (`wasm2maude/wast-runtime-core.maude`). Therefore import modules in wast are supported under the assumption that the frontend linker
  makes the same judgment as `Externaddr_ok`.

### Invocation argument check

`(Val_ok: s |- val : t_1)*` of `$invoke` checks the number and types of the arguments. The
Wasm 1.0 and 2.0 `$invoke` checks only their number (`t_1^n` with `val^n`): an argument of
the wrong type starts the call, and execution gets stuck at the first instruction with no
rule for it. wasm2maude only checks that the export is a function. If `Val_ok` fails, `$invoke` is undefined,
and the `run`/`modelcheck` runtime ends in the `invalid-invocation` state. In this state
no value is returned, so a safety query such as `[]~ returned(rejected)` is vacuously
true. First check that the `rewrite` result is not `invalid-invocation`.

## Common backend and list computation

The entry point of the common backend is `translator/backend/spectec-semantics.maude`.
First, `SPECTEC-SORTS` in `spectec-sorts.maude` declares the common sorts,
then `generated/types.maude` is loaded, and `SPECTEC-BUILTIN-TYPES` in `spectec-builtin-types.maude`
declares the Maude representation of the SpecTec base types (`bool nat int rat real text`),
that is, native imports, type tags, and basic checks. This representation is a representation choice, not the meaning of IL
operations, so it is kept in a file separate from the semantic modules.

Base types are wrapped in a constructor as in IMP (`op #_ : Bool|Rat|Float|String ->
SpectecTerminal [ctor]`). Native sorts are not made subsorts of `SpectecTerminal`, so
prelude operations with the same name do not clash in one kind and no import renaming is needed.
IL `nat`/`int` values are represented as native `Nat`/`Int`, and other values as `SpectecTerminal`.
The translator inserts or removes `#` only when the sort of a value differs from the sort its position expects
(`Iter.coerce`): when a native value goes into a list, option, or tuple element, a constructor or def argument, a record field,
or a `typecheck` target, it becomes `# V`; when it is taken out, a pattern matches `# V`, and in the middle of an expression the
partial functions `#rat`/`#bool`/`#string` are used. Results of comparison and logic operations are native, so they are
wrapped in value positions, and arithmetic and comparison operands are taken out as native. CvtE takes and returns native `Rat`.
Constructor argument sorts come from the declaration of the variant type that the `CaseE` belongs to,
and def call result sorts come from the result sort declared by the callee.

Operations by feature are in the following modules in the file `spectec-semantics.maude`.

| Module | Contents |
|---|---|
| `SPECTEC-CONVERT` | numeric type conversion |
| `SPECTEC-LIST` | list representation, checks, operations |
| `SPECTEC-OPTION` | option representation, checks, operations |
| `SPECTEC-TUPLE` | tuple representation, projection |
| `SPECTEC-RECORD` | record representation, lookup, update |
| `SPECTEC-ARRAY` | size of `hint(maude_array)` fields + prelude `ARRAY` representation and operations |
| `SPECTEC-MAP` | size of `hint(maude_map)` fields + prelude `MAP` representation and operations |

convert and list import builtin types, and option, tuple, record, array, and map import list.
The final `SPECTEC-SEMANTICS` collects the seven modules. The common list is
the prelude `LIST{SpectecTerminal}` imported by `spectec-sorts.maude` with only the sort names changed
(`nil`, `__`, `size`, `occurs`, `append` keep their prelude names).
`SPEC2MAUDE-TYPES` in `types.maude` places the per-hint list sorts on this list as subsorts
and overloads only `nil`, `__` at the narrower sorts (it does not instantiate LIST again).
`generated/output.maude` imports `SPECTEC-SEMANTICS` and adds the translated
definitions.

There is one LIST instance, so `nil`, `__`, `size`, `occurs` of typed lists are all the same
prelude operations, and it loads without warnings or advisories. Prelude operation names (`nil`,
`size`, `occurs`, etc.) are in `Prescan.reserved_names`, so a source
definition with the same name gets the `spectec-` prefix (e.g. Wasm `$size` → `spectec-size`).

Nonempty lists are distinguished by the sort `SpectecNeTerminals`, as in the prelude `LIST`
(`SpectecTerminal < SpectecNeTerminals < SpectecTerminals`). The shared list check
`typecheck(T NTS, TYPE)` recurses only when there are two or more elements, and since the empty list is a
valid value of `t*`, `typecheck(nil, TYPE) = true` is kept. For each typed list root,
`NeXList < SpectecNeTerminals` is generated as well. Typed lists share `nil` and `__`.

Two incomparable marked sorts can share terms: a constructor of both source types (in Wasm 2.0,
`CONST`, `VCONST`, `REF.NULL` are both `val` and `instr`), and, for two typed lists, `nil` and the
lists of shared elements. Such a term would have both sorts and no least one, so the signature would
not be preregular (Maude manual, "Terms and preregularity"). The translator (`hintd.ml:add_meets`)
declares their intersection sort `a&b` below both, as the prelude declares `NzNat` below `Nat` and
`NzInt`: the shared constructors get the result sort `a&b`, and if both are typed lists, `A&bList`
is a typed list below both lists, so `nil` has the least sort `A&bList`. An intersection is named by
its components; one is added for the minimal owners of every shared constructor and for every set of
typed lists. They are ordered by the marked sorts above them: `c < a&b` when `c < a` and `c < b`, and
`a&b&c < a&b`. A constructor whose owners give it different payload types or premises is not one
value of both types; it gets no intersection and is rejected (`Unsupported`). Wasm 2.0 has
`instr&val` (`val < admininstr`, `instr < admininstr`).

`typecheck` checks values and lists that belong to `SpectecTerminals`. The failure
equations are also defined with sort variables. An option type `t?` is checked with `iterOpt(t)`,
and its value is `nil` or `V ?` wrapping one value of `t`. Undefined terms that belong only to the kind are
not uniformly turned into `false`, and the check expression of such a term may remain
uncomputed. A generated positive check condition holds only when it is `true`, so an uncomputed check does not
pass either. When extending this to negate the check result itself or compare it with `false`,
a separate contract for handling undefined terms must be set.

The IL translation of `LenE`, `SliceE`, `UpdE` and premises/iterations is kept.
`ListE` uses list concatenation directly and `LenE` uses the prelude `size` directly, so
no separate `[TS]`, `|TS|` notation wrappers are provided.
Membership (`MemE`) uses the prelude `occurs`.
Index, slice, element update, and range update are defined by structural recursion that removes leading elements one at a time, like the prelude `occurs`
(`(T TS)[(s N)] = TS[N]`, `(T TS)[(s N) = K] = T TS[N = K]`).
Slice/splice skip to the start position and then take or drop `COUNT` elements. Therefore
the domain is `N + COUNT <= size(S)`, and an empty slice is allowed up to the end position. Out of range,
no equation applies, so it is undefined. `seq(...)` is one element.
Update and the take part of slice are not tail recursive, so they use stack proportional to the position (count)
(confirmed up to about 260,000 cells with a 64MB stack; overflow at 520,000 cells).

Length is computed with the prelude `size`/`$size` (accumulator).
Repeated lists are built by the direct recursive equations `repeatSeq(0, S) = nil`,
`repeatSeq(s N, S) = S repeatSeq(N, S)`.
Typed lists declare no separate operations and use the prelude operations as they are.

Record lookup/update (`_._`, `_[._=_]`, partial operations) match the field entry with the same name.
A well-typed record has only one entry per name. Lookup or update of a missing field
has no equation, so it is undefined as in the IL.

If `hint(maude_array)` is attached to a sequence field F of a record type
(`{.., F t* hint(maude_array)}`), F is stored not as a list but as `sized-array(size, A)`.
A is the prelude `ARRAY{Nat, Zero}`, and the view `Zero` sets the default value to `# 0`,
so cells that are 0 are not stored (the prelude `insert` removes 0, and `_[_]` returns 0 for a missing
cell). Since the size is kept separately, the length check is not proportional to the number of cells.
The operations are in `SPECTEC-ARRAY`.

| source | Maude |
|---|---|
| `\|e.F\|` | `array-size(e . 'F)` |
| `e.F[i]` | `array-read(e . 'F, i, 1)` |
| `e.F[i : n]` | `array-read(e . 'F, i, n)` |
| `e[.F[i : n] = s]` | `e[. 'F = array-write(e . 'F, i, n, s)]` |
| `e[.F = s]` | `e[. 'F = array-of(s)]` |
| `{.., F 0^n}` | `sized-array(n, empty)` |
| `{.., F s 0^n}` | `array-grow(⟦s⟧, n)` |
| `{.., F s}` | `array-of(s)` |

`array-read`, `array-write` are defined only for `i + n <= size`, like list slice/splice.
`array-of` turns a list into an array. The value of another array field is used as is, without conversion.
A field pattern (`-- if e = {.., F b*}`) binds the array value as is, and before translation
(`def.ml:stored_script`) `b*` is rewritten to `e.F` in the following premises and the result.
In the source `b* = e.F`, so the meaning is the same, and `|b*|` and `b* 0^n` get the array translation of the table above
(Wasm `$growmem`).

Uses outside the table above (reading the field value itself as a list, updating one element, extending with `++`, `CompE` of a record
that has the field) are rejected (`Unsupported`). No `recordConcat` equation is generated for this record type.

A field F with `hint(maude_map)` is stored as `sized-map(size, M)`. M is the prelude
`MAP{Nat, Terminal}` (with the entry operator renamed to `_|=>_` so as not to overlap with ARRAY), and every index from 0 to
size-1 has exactly one entry. There is no default value, so the element type need not contain 0.
So `map-read`·`map-write` directly match the entry with the same key. The prelude `M[I]`·`insert` are not used, because they
search for duplicate entries of the same key every time. A read or write of a missing index has no equation, so,
as in the source, there is no value.
A function `def $f(..) : t* hint(maude_map)` means that its result is such a field, and the calls `$f(..)[i]`,
`|$f(..)|` are translated to map operations. Each clause of the function must return a maude_map field.

A record pattern binds a map field to a variable as is (as for an array). A pattern of the field that
is not a variable (1.0 `$growtable`: `ti = {TYPE .., REFS ?(a)*}`) is matched against `map-list(ti . 'REFS)`,
the stored sequence in index order (`map-list(sized-map(s S, (S |=> T, M))) = map-list(sized-map(S, M)) T`),
so it binds what it binds in the source.

| source | Maude |
|---|---|
| `\|e.F\|`, `\|$f(..)\|` | `map-size(e . 'F)`, `map-size(f(..))` |
| `e.F[i]`, `$f(..)[i]` | `map-read(e . 'F, i)`, `map-read(f(..), i)` |
| `e[.F[i] = x]` | `e[. 'F = map-write(e . 'F, i, x)]` |
| `e[.F[i].G.. = x]` | modify `map-read(e . 'F, i)`, then put it back with `map-write` |
| `e[.F = s]` | `e[. 'F = map-of(s)]` |
| `e[.F[i : n] = s]` | `e[. 'F = map-write-range(e . 'F, i, n, s)]` |
| `e[.F =++ s]` | `e[. 'F = map-append(e . 'F, s)]` |
| `{.., F e.F' s}` (e.F' is a map field) | `map-append(e . 'F', s)` |
| `{.., F s}` | `map-of(s)` |
| record `r ++ r'` | for this field, `map-concat(r . 'F, r' . 'F)` |

`map-write` is defined only for `i < size`, like list update. `map-concat` shifts the right entries
by the left size. The result is the same regardless of the order of shifting. Uses outside the table above (reading the field or call
value itself as a list, range read) are rejected (`Unsupported`). `map-write-range` writes the n elements of s one by
one with `map-write`, so it is defined only for `i + n <= size`, like the list range update.

For a definition with `hint(maude_rule)`, a final premise `x <- xs` that binds the returned variable
`x` from a known collection generates a choice helper. Its rule matches a prefix, a selected element
and a suffix. The definition's equations preserve clause order, including when the chosen collection
is empty. A binding choice in an unmarked definition is unsupported. If `x` is already bound, the
premise is an ordinary membership test.
Bitwise logic operations use native Nat operations that keep the width/operand conditions.
CLZ/CTZ and fixed-size chunks are implemented by matching, and the recursive computations that build the actual result,
such as encoding, accumulation, and reversal, remain.

Popcount and bit reverse are also computed with accumulator equations.
Their invariants are `count + number of 1s in the remaining bits` and `reverse(remaining bits) accumulator`,
respectively.

This correspondence concerns the results and domains for finite ground canonical source values.
`[owise]` membership/record may give results different from the earlier unevaluated term on an unknown symbolic tail,
so narrowing equivalence for free list variables is not claimed.
It is not extended to a preservation proof for source rules, the IL iteration meaning, or the whole model-checking graph.

## Lookup and result checks in the Wasm driver

`findFunc` of run/modelcheck and `findExport` of WAST match before/after an export.
The condition that the prefix has no entry with the same name keeps the existing meaning of selecting the first export.
In particular, it does not skip an earlier global with the same name to select a later function.
For a missing export or a wrong address kind, no normal lookup result is added.

The WAST instance environment is represented with `instances.entry` and associative `instances.concat`.
The identity is `instances.nil`, and `comm` is not attached.
Mapping `cons(k,v,rest)` to `entry(k,v) concat encode(rest)` preserves the existing order and
insertion position. `findInstance` also selects the first identical ID with a prefix condition.
Environment construction in host-provider and module-done uses the same representation.

`match.any` finds one pattern that succeeds among associative alternatives.
For the supported canonical results/patterns, it is the same existence condition as the existing Boolean OR,
and `match.no [owise]` applies only when no pattern succeeds.
`activeFrameDepth` skips the value prefix confirmed by `runtimeResults` and then descends only into the body of the active
FRAME/LABEL/HANDLER. A FRAME of a later sibling is not counted.
`runtimeResults`, positionwise comparison of arguments/results, and construction of the import list are operations that
check all elements or build a result, so the needed structural recursion is kept.

The evidence is §4.3 (conditions and matching), §4.4 (operator attributes), §4.5.4 (owise),
§8.3 (native NAT), §8.14.1 (LIST) of the [Maude 3.5.1 manual](../reference/manual/Maude3.5.1-manual.pdf),
and the LIST/NAT definitions in the installed 3.5.1 prelude. The reason for not replacing it with native MAP is that it would change the
meaning of duplicate keys.

The WAST printer groups a long `Seq` into balanced parentheses to reduce Maude's cost of parsing flat associative
syntax. Each leaf group has at most 8 elements, and only the associativity of `__` is
used. Element order, the argument boundaries of `App`, and the boxing that distinguishes list elements are kept.

The WAST command list is built as one `commands.cons` list (empty input is `commands.nil`)
and put directly into the harness's `rew` start term `script.ready(emptyStore, environment, commands)`.
If it were defined by an equation, Maude would compile all equations of the module before rewriting,
and for a command list containing large modules this compilation is slow (skip-stack-guard-page: 8.8 s → 3.0 s).
The encoding and order of each command are unchanged, and the SpecTec execution rules and the general Wasm run/modelcheck
output are not changed.

WAST host memory (spectest `memory`) is built as `sized-array(size, empty)` because `BYTES` of `meminst` is a `maude_array`
field (`wast_host_encode.ml`, `stored.ml`). The memory and
data instances of a module are built by the translated `allocmem`/`allocdata`.

[language]: https://github.com/WebAssembly/spec/blob/b07507e80210a8640b7655355714b8e931a0b807/spectec/doc/Language.md
[type-premises]: https://github.com/WebAssembly/spec/blob/b07507e80210a8640b7655355714b8e931a0b807/spectec/doc/Language.md#premises
[formal]: https://github.com/WebAssembly/spec/blob/b07507e80210a8640b7655355714b8e931a0b807/spectec/doc/semantics/il/

## Source hints and handwritten implementations

The target is the [fixed Wasm source](../spectec/REVISION) and the hints attached to that source.
A hint makes explicit a boundary that is hard to translate directly; it is not permission to add a computation that is not in the source.

### Translation interface

| Hint | Role and applicability conditions |
| --- | --- |
| `maude_sort` | Gives a source type a separate Maude sort and list representation. Incomparable sorts that share terms get an intersection sort. Without it, the general `SpectecTerminals` representation is used. |
| `maude_subsort "T"` | Subsort relation between the marked source types. A wrong target or a cycle is rejected. |
| `maude_array` (record field) | Stores this sequence field of a monomorphic record type as a size + prelude `ARRAY` (default value 0). Field access is limited to length, element and range reads, and range and whole writes; construction is limited to `0^n`, `s 0^n`, and lists. Other uses are rejected. 0s in the elements are not stored, so the element type must contain the number 0. A range write must keep the length (`x*[i : n] = y*` with `|y*| = n`): the formal IL (`UPD-SLICE-inb`) and `eval.ml` also allow another length, which a fixed-size array cannot represent, so such a write has no result. These conditions are not checked (they hold for Wasm: `byte`, and every `$with_mem` caller writes `n/8` bytes into a range of `n/8`). |
| `maude_map` (record field, function) | Field: stores this sequence field of a monomorphic record type as a size + prelude `MAP` (an entry at every index). Field access is limited to length and element reads and element, range (`map-write-range`), and whole writes and extension `=++` (`map-append`); construction is limited to lists, `e.F s`, and record `++`. Function: the result is a maude_map field, and calls are used only for length and element reads. Other uses are rejected. |
| `k_heatcool`, `k_heatcool "v_1 ... v_k"` (rule) | Translates the rule by heating (a rule) and cooling (equations), split/plug of K book §5.4.5. With `"v_1 ... v_k"`, the rule is a sequence context: the named consecutive variables of the conclusion input sequence (the group) are matched as one variable, the hole is the group variable that the execution premise steps, and its relation gets `identifyFocus` rules. The applicability conditions are in [scope](#k_heatcool-scope) below. |
| `unfold_context` (rule flag) | Compose a recursive sequence context with execution rules. See [sequence contexts](#sequence-contexts-and-split-requests). |
| `split_head` (relation flag) | Expose the first non-value in the request signature and its calls. See [split requests](#sequence-contexts-and-split-requests). |
| `unfold_bridge` (rule flag) | Specialize a single execution premise by its child rules. Each bridge opts in independently. See [bridge unfolding](#bridge-unfolding). |
| `k_heatcool_proper "v_1 ... v_k"` (rule) | As `k_heatcool "v_1 ... v_k"`, and the group is split by sort at its first element that is not a value (`k_proper` on the element type). A group that is only the input sequence `x*` of an execution premise is no sequence context: the rule splits `x*` so that the start condition takes the parts (`heatcool.ml:split_premise_sequence`). A rule whose premise relation has such a context needs it. |
| `k_proper "v"` (`syntax e`) | `v` (a `maude_sort` subsort of `e`) is the value type of `e`. Lists of `e` get the sorts `Proper<E>List` (first element that is not a value is not `maude_result`) and `NonProper<E>List` (values only, or the first such element is `maude_result`), and `<E>NonValue` for one element that is not a value (`hintd.ml:proper_of`, `typd.ml:proper_list`). |
| `maude_result` (variant case) | The constructor is not a value but ends the work of a context (a jump or a trap); it needs `k_proper` on a type above it (`hintd.ml:results_of`). |
| `k_focus_det` (variant case) | Every `identifyFocus` rule whose focus starts at this constructor (the first element that is not a value, under `k_heatcool_proper`) has a unique result, so it is emitted as `eq`/`ceq` instead of `rl`/`crl`; heating still uses `identifyFocus(...) => {...}`, which an equation satisfies in zero steps. The constructor gets `<C>ProperDet` (or `<C>ResultDet` with `maude_result`), with `<E>Det < <E>NonValue` and an `identifyFocus` overload on `<E>Det`. Uniqueness is an assumption of the hint, not checked by the translator; a constructor without `k_proper` above it, or a value, is Unsupported (`hintd.ml:det_edges`, `heatcool.ml:focus_det`). |
| `substitution_partition` (rule) | On a `k_heatcool "v_1 ... v_k"` rule: the heating rule becomes instances whose substitutions partition the sequence variables of its pattern by the first nonempty one; every instance keeps all conditions (`heatcool.ml:heat_rules`). |
| `partial_eval "i"` (rule) | On a partitioned `k_heatcool_proper` sequence context, omit a singleton group instance only if the selected source premise is false with empty residual sequences. |
| `identifyFocus "i_1 ... i_k"` (rule) | The `identifyFocus` rule made from this rule keeps its premises `i_1 < ... < i_k` (counted from 1 in the source rule), in source order, as conditions. Use it for enabling conditions: premises that decide whether the rule applies to the focus without computing its result, such as a premise that fixes the length of an input part (the `n` of `val^n`, `Step_read/block`: `-- if $blocktype_(z, bt) = t_1^m -> t_2^n`) or one that tells rules with the same input pattern apart (`Step/call_ref-func` and `-hostfunc-res`: `-- if fi.CODE = FUNC x (LOCAL t)* (instr*)` / `_HOSTFUNC hf`). A premise that computes the step's effect (`$hostcall`) is left to the rule, so the focus does not compute it twice. Ignored when the spec has no `k_heatcool` sequence context (there are no `identifyFocus` rules). Rejected: a rule that gives no `identifyFocus` rule while a sequence context exists, a missing or repeated position, an execution premise, `otherwise`, an iterated premise. |
| `maude_kind` | Declares the result of a function with the partial arrow `~>`. A general function without this hint is declared with `->`. A function that contains a case premise check is also `~>` ([value construction and type constraints](#value-construction-and-type-constraints)). |
| `maude_rule` | Selects rewriting for a definition with a rewrite premise or a final membership choice. The latter uses a choice rule and equations for the clauses. |
| `inverse $g` | Obtains a missing argument with the declared inverse function g and rechecks the pattern and the forward result. The argument order and signature are checked. |
| `builtin` | Generates nothing. The handwritten files declare the operator with its arrow (`translator/builtins/wasm-VERSION-ops.maude`, module `SPEC2MAUDE-BUILTIN-OPS`, on `core-ops.maude` and, for 2.0 and 3.0, `vector-ops.maude`) and implement it (`wasm-VERSION.maude` on `core.maude` and `vector.maude`). The generated module includes `SPEC2MAUDE-BUILTIN-OPS`. An operator declared with `~>` has memberships (`mb`/`cmb`) in the implementation files for the inputs of its formal domain where it has a result, and only there (`cmb extend--(MB_M, MB_N, U, MB_I) : Nat if MB_I < 2 ^ MB_N .`). The domain follows the IL definition where it differs from the prose of `numerics.rst`: signed `$extend__` at width `0` has no result (the IL uses `2^(N-1)`), while the prose formula gives `0`. A builtin without an operator in the `--builtins` files, or with `maude_kind`, is rejected. |
| `maude_compute` | Translates the relation to a partial operation that computes the output after one plain `~~` or `:`. |
| `maude_check` | Translates the relation to a partial Bool check that takes all components. It is `true` if the relation holds, and has no result otherwise. |
| `maude_memo` (relation/def flag) | Adds Maude's `[memo]` attribute to the operator of a `maude_compute` relation or of a definition translated by equations, so a repeated call reuses its result (`decd.ml:translate_decl`, `reld.ml:translate_decl`). The operator is defined by equations only, so the remembered result is the one equational reduction gives again. Rejected on other relations and rules, on `builtin` and `maude_rule` definitions, and on a definition with def parameters. |
| `maude_subsume` (rule) | This rule of a `maude_compute` relation is in check form. It becomes a separate Bool operation named after the rule (`Ref_ok/sub` → `Ref-ok-sub`), and a call whose output is also known calls this operation. Only a call whose output is unknown calls the compute operation. |
| `maude_trans "C" ...` (rule) | The transitivity rule `R(.., h1, h2) :- R(.., h1, x), R(.., x, h2)` of a `maude_check` relation. The intermediate x is chosen among the listed nullary constructors, and the first premise uses the `-step` operation that excludes this rule. |
| `maude_assume "R" ...` (rule/def) | The premises of the listed relations are not translated. This is an assumption that the input already satisfies those premises, and the justification is recorded in the scope below. If a listed relation is not in the premises, it is rejected. |

`show`, `macro`, `desc`, `name`, `prose`, `tabular` are for document presentation and do not
select an execution method. That a hint passes the format check and that a handwritten implementation is correct
are separate checks. Source functions and rules are not deleted because they are unused.

### Application in Wasm

- `inv_concat_` recovers `(j_1 j_2)*` of the actual vector source two elements at a time.
  `inv_concatn_` recovers it with the positive byte width determined by the storage.
  It is not extended to an inverse relation that finds all splits of a list of arbitrary length.
- The `inverse` target of `$fbits_` is `$inv_fbits_`. The previous `$inv_ibits_` notation
  was corrected by a local hint fix. The computation of the function is not changed.
- Hints are attached to type-checking relations only when they appear in premises of execution rules and functions.
  `Expand`, `Ref_ok` are `maude_compute`; `Val_ok`, `Num_ok`, `Vec_ok`,
  `Reftype_sub`, `Heaptype_sub`, `Deftype_sub` are `maude_check`.
  Validation relations without a hint (`Module_ok`, `Externaddr_ok`, etc.) are not translated, and
  definitions that use them as premises are not supported.
- `Ref_ok/sub`: `maude_subsume`, `maude_assume "Reftype_ok"`.
  The other rules each compute the actual type for one ref constructor (partial).
  The check `Ref-ok-sub(s, ref, rt)` tests whether that type is a subtype of `rt`.
  Since `Reftype_sub` is reflexive and transitive, this is the same as a derivation that nests `Ref_ok/sub` several times.
  `Reftype_ok {} |- rt` is the assumption that `rt` is a `$inst_reftype` result of a validated module or
  the type of a store instance, and is therefore closed and well-formed (not proved).
  If an unclosed `_IDX` type comes in, it may accept more than the source.
- `Heaptype_sub/trans`: `maude_trans "ANY" "EQ" "I31" "STRUCT" "ARRAY" "FUNC" "EXN" "EXTERN"`,
  `maude_assume "Heaptype_ok"`. All candidates are OK by `Heaptype_ok/abs`, so
  omitting `Heaptype_ok` is not an approximation. If bottom types (`NONE`, `NOFUNC`, `NOEXN`,
  `NOEXTERN`, `BOT`) are added to the candidates, a false query such as `NOFUNC <: ANY`
  cycles between `NONE`/`NOFUNC`. Chains through bottom are handled directly by the none/bot rules.
  Deftype intermediate values are handled by the recursion of `Deftype_sub/super`. This completeness rests on an inductive argument
  for C = {} and closed types (semantic review, not proved).
  For all 169 pairs of abstract heap types, the results were compared with values computed from the source definition, confirming agreement and termination.
- Queries during execution have C = {}, so the `_IDX`, `REC` rules are translated but do not apply.
- `BYTES` fields of `meminst` (and of `datainst` in 3.0): `maude_array`. The source keeps memory (1 page = 65,536 cells) and
  data segment bytes as the list `byte*`. With a list, the range check `|$mem(z,x).BYTES|` counts
  the cells every time, and memory creation builds an element per cell (confirmed in the Maude profile).
  The source uses are length, element and range reads, range write (`$with_mem`), whole write (`$with_data`),
  `0^n` construction (`allocmem`), list construction (`allocdata`), and `b* 0^n` after a field pattern (`growmem`),
  all of which are forms in the table above. A byte 0 corresponds to the default value in the form `%_byte(0)`.
- `FUNCS`, `MEMS` fields of `store` and the `REFS` field of `tableinst`: `maude_map`. Wasm 1.0/2.0 also read
  the whole fields through `$funcinst(z)`, `$meminst(z)` (marked `maude_map` as functions), append with
  `s[.FUNCS =++ fi]`, and 1.0 writes a table range in `$initelem`.
  The source `$s(z).FUNCS[a]`, `$mem(z,x)`, `|$table(z,x).REFS|` count up to a cells or the size in a list,
  and the store accumulates the functions and memories of all modules of the script (Maude profile: about 40% of rewrites
  in return_call*, call_indirect; 37% in memory_copy (33 modules)).
  The source uses are element and length reads, element writes (`$with_table`, `$with_meminst`), writes inside an element
  (`$with_mem`), whole write (the tableinst value of `$with_tableinst`), list construction (`alloctable`), `r'* r^n` after a field pattern (`growtable`),
  and store `++` (`alloc*`), all of which are forms in the table above. The element types (`funcinst`, `ref`) have no default value, so
  MAP is used instead of ARRAY.
- Which fields are stored (decision, 2026-12-09). Scope: the sequence fields of the record types reachable from the
  configuration of the execution relation (state = store and frame: the store, the instances, `moduleinst`, `frame`).
  The validation and syntax records (`context`, `free`) are not states and keep lists. In that scope, every field whose
  source uses are all forms of the tables above is stored: as `maude_array` if its element is a number with 0
  (`byte`) and the spec fills it with zeros (`0^n`, `s 0^n`) or slice-reads it, otherwise as `maude_map`
  (2.0 `datainst.BYTES` is built from a list and read by index, so it is a map). A definition that returns such a whole field (`def $globalinst((s; f)) = s.GLOBALS`)
  is marked `maude_map` as a function. Each field was checked alone and all together by translating with the hint and
  comparing the diagnostics.

  | Version | `maude_map` fields | functions | kept as lists, with the use outside the tables |
  | --- | --- | --- | --- |
  | 1.0 | `store` FUNCS GLOBALS TABLES MEMS; `moduleinst` TYPES FUNCS GLOBALS TABLES MEMS EXPORTS; `tableinst.REFS`; `frame.LOCALS` | `$funcinst` `$globalinst` `$tableinst` `$meminst` `$funcaddr` | none |
  | 2.0 | `store` FUNCS GLOBALS TABLES MEMS ELEMS DATAS; `moduleinst` TYPES FUNCS GLOBALS TABLES MEMS EXPORTS; `tableinst.REFS`; `eleminst.REFS`; `frame.LOCALS` | as 1.0, and `$eleminst` `$datainst` | `moduleinst` ELEMS DATAS (whole read in `$allocmodule`) |
  | 3.0 | all ten `store` fields; `moduleinst` TAGS GLOBALS MEMS TABLES FUNCS DATAS ELEMS EXPORTS; `tableinst.REFS`; `structinst.FIELDS`; `arrayinst.FIELDS`; `frame.LOCALS` | none | `moduleinst.TYPES` (whole list to `$subst_all_valtype` in `$inst_valtype`), `eleminst.REFS` (slice `REFS[i : n]`), `exninst.FIELDS` (whole read in `throw_ref-handler-catch`) |

  `context` fields together hit a translator limit: in 3.0 `Module_ok`, the premise `C' = {.., GLOBALS gt_I*, .., REFS x*}`
  lists the other fields as `[]`, and a record pattern is supported only if every stored field in it binds a variable
  (or, for a map field, is matched by a non-variable pattern).

### Numeric builtins and profile

Wasm f32/f64, bits, bytes, and rounding are the responsibility of the source `hint(builtin)` implementations.
Translation support for IL Real operations and support for Wasm floating-point builtins are distinguished.
IL Real operations that are not in the current Wasm input are not supported. This does not mean that Wasm f32/f64
builtin support is removed.
Numeric builtins are compared with the Wasm numeric definitions of the corresponding revision.

The current profile is Wasm DET with `ND=false` and relaxed choice 0. Arithmetic NaN generation is distinguished from
negate, abs, copysign, and reinterpret, which preserve sign/payload.
The resource-failure choice of memory/table grow remains. DET results are not generalized to results for all
NaN and relaxed choices of the full profile.
Wasm 1.0 and 2.0 have no profiles. Their NaN propagation (numerics, `nans_N`) leaves the sign of a NaN result
open and gives a canonical payload when every NaN input is canonical, any arithmetic payload otherwise. The
float builtins are shared; only `float-default-nan` differs per version: 3.0 returns the positive canonical NaN
(deterministic profile), 1.0 and 2.0 return both canonical NaNs, so each sign is a separate rewrite. This is the
source's result set exactly, except after a non-canonical NaN input: the source then allows every arithmetic
NaN (2^23 for f32, 2^52 for f64, with both signs), and the backend gives the two canonical ones, which are among
them. Every result is a source result; the other arithmetic payloads are not produced. This is an assumption of
the backend, not of the translation. The official tests check such results as `nan:arithmetic`, which the
canonical NaNs satisfy; the reference interpreter also returns a single NaN (`Fxx.determine_binary_nan`).

`otherwise` must preserve the condition that no earlier applicable rule of the source exists.
`ElsePr` of an execution `RelD` first aligns the variables of the preceding input pattern with the current input, and
directly outputs the complement of the already known pure conditions. Relation parameters are
fixed, and the multiple matching possibilities of iterated sequence variables are not chosen arbitrarily.
A relation call that `Prem.translate_rulepr` translated to a Bool condition is negated directly as `P =/= true`,
and an equation condition with an already known result as `left =/= right`.
If a preceding type guard or new variable binding that the current caller cannot guarantee, or another matching
possibility of the input pattern, remains, the existing enabled helper is used. A rewrite condition cannot be translated
to an equational enabled helper, and the existing diagnostic is kept.

Input overlap is decided by recursively comparing source `CaseE`·`TupE`·`ListE`·`CatE`·`IterE` and the
constructors of the declared types. A sequence that necessarily contains a constructor not in the element type
does not overlap that input. Type parameters and recursive aliases whose closed constructor set cannot be
confirmed are conservatively left in the check.
No branching is done on rule or instruction names.

If a preceding `MatchCond` and a pure binding of the current fallback decompose the same computed result with the same
structure, the output variables are also aligned and reused. If the decomposition is not unique because an associative spine has several sequence
variables, this reuse is not done. A value obtained after an execution
premise is not brought into an earlier otherwise check. When the helper failure condition of an earlier
otherwise can also be checked directly with the current binding, it is replaced by the identical direct failure condition
already obtained in that caller's scope.

The 35 execution `ElsePr`s of the current Wasm source are translated as 31 checked directly on input values,
2 that reuse the fallback binding (`array.copy-gt`, `array.init_data-num`),
and 2 that use a helper (`throw_ref-handler-next`, `array.init_data-zero`).
The helper functions referenced by the last two source rules are 5 in total: 4 catch branches and
1 array range check. This is the result of the method that keeps one source rule as one execution rule,
and it is not a claim that the helpers are unavoidable even when splitting all rules is considered.
The `true` equation of a helper uses the input pattern of the preceding rule directly on the left-hand side and
checks the remaining conditions of that rule. A `false [owise]` equation that takes a general input handles
the cases where the input pattern or conditions do not match.

Value equality is inverted between `==` and `=/=`. Inversion of numeric comparisons and Bool De Morgan are applied only to
total comparisons. Comparisons and logic expressions in which a partial computation may remain are expressed as a whole
`P =/= true`, which preserves the application failure of the helper that returned `false [owise]` even for unevaluated conditions.
The automatic type check of a helper is removed only when the same check is guaranteed on the aligned inputs of all callers,
and it is checked first in the caller's execution rule.
The internal state of a context is distinguished from the source state. Agreement of search results is not a
preservation proof for arbitrary LTL properties; the current limits are recorded in [limits of verification and model checking](#limits-of-verification-and-model-checking).

### Bridge unfolding

Choose at most one of `k_heatcool`, `k_heatcool_proper`, `unfold_bridge` and `unfold_context`
per rule. Repeated or combined choices are unsupported. With none of them,
execution premises become rewrite conditions.

For Technique B ③-a, replace `hint(k_heatcool)` with `hint(unfold_bridge)`
on the bridge rule. Switch back to `hint(k_heatcool)` to restore heating and
cooling. The two independent choices in
`wasm-3.0/4.3-execution.instructions.spectec` are

```spectec
rule Step/pure:
  z; instr* ~> z; instr'*
  -- Step_pure: instr* ~> instr'*
  hint(unfold_bridge)

rule Step/read:
  z; instr* ~> z; instr'*
  -- Step_read: z; instr* ~> instr'*
  hint(unfold_bridge)
```

The hint unfolds one `RulePr` in a `RuleD`. For a bridge
`S(L) => T if R(P) => Y` and each child rule `R(A) => B if C`, rename
variables apart, match `P` against `A`, then extend that substitution with
`Y ↦ B`. Apply it to `S(L)`, `T` and any remaining result checks. Keep
all of `C` before those checks, including bindings for computed results.
This instantiates only bridge variables. Each child rule contributes its own
rule, even if several children have the same input. The connection to formal
IL `Step_prems/REL` is the fresh child premises and equality of the two
relation tuples under substitution.

For example, if `Act(n) => n + 1`, a bridge
`Move(a ; b ; c) => c ; a ; y if Act(b) => y` specializes to
`Move(a ; n ; c) => c ; a ; n + 1` (with the result checked by matching).
The translator does not inspect the number or meaning of configuration
fields. A scalar relation works the same way.

* Both relations are unparameterized. The only premise calls a different
  execution relation with ordinary, non-heated rules.
* Premise inputs are bound variables, constructor patterns over them or
  type-preserving identity iterations at the declared types. The result
  must be one fresh variable of the full output sort. A guard preceding the
  call, a narrowing coercion or a filtered result is unsupported.
* Matching is directional and structural. Repeated variables must match
  identical terms. If any child needs more general unification (including
  associative sequence splitting), reject the hint for the whole bridge.
  The usual child translation and focus-filter assumptions still apply.

Compare completed source steps after plugging holes. The intermediate bridge
requests and holes disappear on this path. Direct calls to the child relations,
sequence contexts, block handling, and the driver keep their original translations.

### Sequence contexts and split requests

The checked-in Wasm 1.0, 2.0 and 3.0 sources use three independent optimizations.
They select `unfold_bridge` on `Step/pure` and `Step/read`, `unfold_context`
on `Step/ctxt-instrs`, and `split_head` on the relation. Blocks and
multi-step rules retain their heating hints.

```spectec
relation Step: config ~> config hint(split_head)

rule Step/ctxt-instrs:
  z; val* instr* instr_1* ~> z'; val* instr'* instr_1*
  -- Step: z; instr* ~> z'; instr'*
  -- if val* =/= eps \/ instr_1* =/= eps
  hint(unfold_context)
```

**Context unfolding.** For a single recursive premise that steps `X` to
`Y`, the conclusion must replace `L X U` by `L Y U`. The other fields pass
the premise inputs and outputs through as independent variables. The only
other premise must test that at least one outer list is nonempty. Each
side consists of unrestricted list variables of the same type on that side.
The lists may be empty and are closed under concatenation. Consequently
nested left contexts concatenate from outside in and right contexts from
inside out. One layer represents any finite nesting. The empty context
represents the original execution rule. This is why the combined rule can
omit the context test. All execution premises and result checks stay in place.

```maude
crl R(S ; P) => T ; Q if C .
--- With unfold_context
crl R(S ; L P U) => T ; L Q U if C .
--- With split_head as well, for P = A H B
crl R(S, L A, H, B U) => T ; L Q U if C .
```

The outer list variables keep their source names. Rename them apart from
the inner rule, including its conditions, before constructing the combined rule.
For a computed configuration, the IL type must reduce to one explicit
constructor with the same mixop and field types as the context. Match the
result after its original conditions and plug it into the same surrounding
lists, including two empty lists. Otherwise report `Unsupported` because
matching a different result such as `DONE` would lose a base transition.
See `test/non-wasm/unfold-context-computed` and `unfold-context-result`.

Suspended blocks still need their own continuations. Keep an empty-context
case and guard the outer sequence hole by the nonempty test. The block
focus predicate, open holes, and `close` retain the heating contract.
With `unfold_context` the relation has no `identifyFocus` rules, so `k_focus_det`
does not change its execution rules.
Compare complete source steps after closing holes. Several ways to consume
operands or tails can still yield different successors.

**Splitting.** The input must be a typed list or a constructor with one
unambiguous typed list field. The relation has one input and no parameters.
The element type must declare `k_proper`. Replace the list in place by the
value prefix, the first non-value and the remaining list. Other fields retain
their order. A bare list gives three arguments. A configuration with one
other field gives four. Output types stay unchanged. Each base pattern must
expose a non-value. A value-only transition, ambiguous field, or unsupported
split is diagnosed. Each generated statement is rewritten on its own: the
arguments of the request are separated, and in a rule that passes its whole
sequence `x*` on to a premise, `x*` becomes `VS HEAD REST`. Such a rule is not
applied to a sequence of values only. This is the assumption of the hint: the
premise has no step for such a sequence. The translator does not check it here;
a relation with a hinted sequence context rejects such a premise rule when it
builds the focus patterns.

The request signature changes for external clients too. The Wasm encoder
reads `split_head` from the SpecTec source. See the
[driver selection contract](ARTIFACT.md#reusable-wasm-calls-in-a-composed-model).
For instance, Wasm 3.0 uses the following rule and driver condition.

```maude
rl Step(Z, VAL*, NOP, INSTR_1*) => Z ; (VAL* INSTR_1*) .
crl [step] : exec(< Z ; (VS (H RS)) | HS >) => exec(< K | HS >)
  if Step(Z, VS, H, RS) => K .
```

See `test/non-wasm/split-head-list` for a stateless relation and
`test/non-wasm/split-head-middle` for state on both sides of the sequence.

### k_heatcool scope

The unary examples below describe the heating configuration. To restore
it, remove `split_head`, replace the two `unfold_bridge`
annotations with `k_heatcool`, and replace `unfold_context` with
`hint(k_heatcool_proper "val* instr* instr_1*") hint(substitution_partition) hint(partial_eval "2")`
(`admininstr` for `instr` in Wasm 1.0 and 2.0).
Regenerate the semantics from the modified source.

**Without an execution hint.** A rule with execution premises is translated directly: a conditional rule whose rewrite
conditions are the execution premises and whose other conditions are the remaining premises. For
`Step/ctxt-instrs`:

```maude
crl Step(Z ; (VAL* (INSTR* INSTR_1*))) => Z' ; (VAL* (INSTR'* INSTR_1*))
  if Step(Z ; INSTR*) => Z' ; INSTR'* /\ _or_(VAL* =/= nil, INSTR_1* =/= nil) .
```

Condition order: conditions follow the source premises, except that a condition is placed after the conditions that
bind its variables (`maude_il.ml:schedule_rule_conditions`). This rule is therefore correct but not executable: for
the split `VAL* = INSTR_1* = nil` the rewrite condition `Step(Z ; INSTR*)` searches the same term again, which does
not terminate (Maude overflows the stack). `k_heatcool` with a sequence context removes this rewrite condition.
Without a `k_heatcool` sequence context there are no `identifyFocus` rules, so `identifyFocus` hints have nothing to apply to and are ignored: the output equals that of the same spec without them.

**With the hint.**

`hint(k_heatcool)` translates a rule with execution premises by heating and cooling, following split/plug
(K book §5.4.5): splitting is a rule, since a term may split in several ways, and plugging is an equation.
The optional `unfold_bridge` specialization is described above. The translator reads the rule; it does not divide rules by the Wasm
names of relations or constructors.

For a hinted rule `C ~> C'  -- R_1: c_1 ~> c_1' ... -- R_k: c_k ~> c_k'` (other premises in between):

```maude
rl  [r-heat] : C => R_1(c_1) ~> hole_1 .                             --- heating, a rule
                                                                      --- (crl ... if identifyFocus<Rule>(c_1) without a sequence context,
                                                                      ---  crl ... if identifyFocusContext(c_1) with one)
eq  [r-next] : c_1' ~> hole_1 = R_2(c_2) ~> hole_2 .                  --- next execution premise
eq  [r-cool] : c_k' ~> hole_k = C' .                                  --- cooling, an equation
```

- The heating left side is the conclusion input, the request is the premise input, and the cooling right side is
  the conclusion output. Each hole keeps only the already bound variables that the result pattern, the remaining
  premises, and the conclusion need. General premises keep their order before and after each execution.
- Labels are the lowercase rule name with `-heat`, `-next`, `-cool` (`step-ctxt-frame-heat`).
- The heating has a start condition: the premise input has a focus, a part that some rule of the premise's relation
  can step. It is necessary for the premise, so it prunes heating without losing a successor: the inner rules still
  check all their premises when the request executes. For a relation without a sequence context it is an
  `identifyFocus<Rule>` equation (below); for a relation with one it is
  `identifyFocusContext(⟦ins'⟧) = true`, which holds exactly where `identifyFocus` finds a focus, so a context
  rule does not heat a body that has nothing to step (`LABEL_ n {instr*} val*`). The heating does not use the split,
  so the condition is an equation instead of a search.
- Request sorts and return sorts are distinguished, and the hole argument of `_~>_` is `[frozen (2)]`.
- ElsePr and IterPr in a hinted rule and rewrite-backed expressions are Unsupported with a diagnostic.

**Sequence context.** `hint(k_heatcool "v_1 ... v_k")` names the group: consecutive variables of the conclusion
input sequence. For the rule
`C[a l_1 ... l_m x* r_1 ... r_n b] ~> C'[a l_1 ... l_m x'* r_1 ... r_n b]  -- R: ...x*... ~> ...x'*...`
with group `l_1 ... l_m x* r_1 ... r_n`, the hole `x*` is the group variable that is the input sequence of the rule's
one execution premise; `l_i`, `r_j` are the slots that `identifyFocus` returns. The parts `a`, `b` outside the group
need not be variables and stay in the heating pattern, matched by Maude as written. The translator checks that the
group is one run of variables in one sequence of the conclusion input and contains exactly one input sequence of the
execution premise; otherwise it reports the hint as Unsupported. The hint chooses only where the sequence is split
(by the heating match or by `identifyFocus`); every source decomposition is still one match. In Wasm,
`Step/ctxt-instrs` groups the whole sequence, `"val* instr* instr_1*"` (1.0 and 2.0:
`"val* admininstr* admininstr_1*"`), and is the only sequence context. A relation has at most one, and a sequence
context of a relation with parameters is Unsupported (`heatcool.ml:open_declarations`). Other premises, such as
`-- if (val* =/= eps \/ instr_1* =/= eps)`, stay conditions of the heating rule.

**k_heatcool_proper.** With `k_heatcool_proper` the group is matched as `VALS PINSTR INSTRS` (names from the source
types `val`, `instr`): the values before its first element that is not a value, that element (`<E>NonValue`), and
the rest. Every sequence with such an element has exactly one such split; a sequence of values only is not heated.
`identifyFocus` and `identifyFocusContext` then take the configuration components except the sequence, followed by
the three parts (`heatcool.ml:focus_args`, `heatcool.ml:split_at_nonvalue`); a focus pattern whose sequence has no
element that is not a value, or with a part before it whose sort is neither a value sort nor below `<E>NonValue`,
is Unsupported. With `substitution_partition` the heating
rule is split by the first nonempty sequence variable of `VALS PINSTR INSTRS` (example 3).

**partial_eval "i".** This optional hint requires both `k_heatcool_proper` and
`substitution_partition`. The positive index counts premises written in the source
rule from one, before condition scheduling. It selects one `IfPr` comparing a residual
sequence variable with `eps` by equality or inequality, or a disjunction of such tests.
Duplicate hints, other expressions and non-list residual slots are Unsupported.

For each generated focus pattern, the translator checks that the focus itself
contains a non-value element. Every successful focus decomposes the group into
the concatenation of left slots, focus and right slots. If the partition substitution
leaves just one element in the group, the lengths sum to one and the focus takes
at least one. All residual slots must therefore be empty. If the selected condition
is false under that substitution, no ground instance can apply. Failed focus searches
cannot enable the rule either. The translator omits just these instances and keeps
all other rules, conditions and labels unchanged. Parts outside the group do not
contribute to its length. This argument assumes the generated focus rules define
all focus results and the sequence representation preserves length and concatenation.

The relation of a sequence context gets `identifyFocus`, which finds a part of the sequence that the relation can
step:

```maude
op identifyFocus : Config -> FocusSearch [frozen (1)] .
op {_|...|_} : L_1 .. L_m Config R_1 .. R_n -> FocusTarget [ctor] .   --- one slot per context variable
```

With `k_heatcool_proper` the domain is the configuration components except the sequence, then
`VList ENonValue EList` (in Wasm 3.0 `SpectecTerminal ValList InstrNonValue InstrList`).

- One rule per rule of the relation, except sequence contexts: the rule's input sequence `p` anywhere in
  the context sequence, `identifyFocus(C[l p r]) => {l | C[p] | r}`. The slots have the sorts of the context
  variables, so in Wasm the prefix is a `ValList` because the source variable is `val*`.
- A rule whose only premise steps another execution relation is a bridge when the rule's sequence is a variable that
  occurs in the premise: it passes its whole sequence on (`Step/pure`, `Step/read`). The rules of that relation give
  the patterns, unified into the bridge's input. A rule that steps a part of its sequence
  (`z; (BOX instr*)  -- Steps: z; instr* ~>* ...`) is a pattern of its own (`hintd.ml:focus_patterns`).
- A pattern keeps the conditions of the rule's input patterns (membership such as `typecheck(VAL, val)`, the
  length of `val^n` when `n` is bound by another occurrence) and, in source order, the premises that the rule's
  `hint(identifyFocus "i ...")` selects (the `i`-th premises of the source rule, counted from 1). Each is a
  condition of the rule, so it holds wherever the rule applies; the rule checks all its premises again when the
  focus executes. Without these, a pattern such as `val^n (CALL_REF ..)` also matches with the wrong `n` and gives
  a split that no rule can step, and rules with the same input pattern (`call_ref-func`, `-hostfunc-res`) give the
  same focus twice. Execution premises are never kept: `Step/ctxt-label`, `-handler`, `-frame` give the patterns `LABEL_ n {..} instr*`, ... without a
  condition on the body, which the request checks after heating. A condition that runs `identifyFocus` on the body
  would repeat the search of every nested context at every level.
- `identifyFocus` is defined by rules: one sequence may have several foci with different successors
  (trap-instrs: `c1 TRAP NOP` has the successors `TRAP`, `TRAP NOP`, `c1 TRAP`). An equation would keep one of them.
- Each focus rule also gives `eq identifyFocusContext(C[l p r]) = true` with the same pattern and conditions
  (`op identifyFocusContext : Config -> Bool`). Every equation has the result `true`, so overlapping patterns are
  confluent; on a sequence with no focus the term stays unreduced and a condition `= true` fails. A focus rule with a
  rewrite condition has no such equation and is reported as Unsupported.

The first execution premise on relation R has the start condition `identifyFocusContext(c)` when R has a sequence
context (with `k_heatcool_proper`, on the parts of `c`). Otherwise its start condition is `identifyFocus<Rule>(c)`,
named after the relation and rule of the hinted rule (`identifyFocusStep-pure`; rule names repeat across relations),
a Bool equation per rule of R with the same
conditions as a focus pattern: the conditions of the rule's input patterns and the premises that its
`hint(identifyFocus "i ...")` selects (`Step_read/block` checks `val^m` with `m` from its block type). Without them
the heating also enters a request that the rule then rejects (`CONST 1  BLOCK` with a block type that takes no
value). The answer is `true` or no result, so these are equations; a rewrite condition there is Unsupported.

**Open holes.** A relation R with a sequence context also gets `KCont` (its configurations and open terms, below R's
request sort), `KOpen < KCont`, and `close : KCont -> Config` with `close(c) = c`; with `k_proper` on the sequence
element also `ProperConfig < Config`, the configuration constructor on a `Proper<E>List` sequence
(`heatcool.ml:open_declarations`). One step of R returns a `KCont`. There is no `KCont ~> H`: a hole term is a `KCont`
only when open (`KOpen`), so a configuration whose cooling fails is no driver state.

Between steps, the open holes are a stack behind the configuration that the next step executes, as in K's
`<k> C ~> K </k>`: `op <_|_> : KCont HoleStack -> KState`, and `close : KState -> Config`. The stack is a list
with identity, as `LIST` in the Maude prelude: `subsort Hole < HoleStack`, `op nil : -> HoleStack`,
`op __ : HoleStack HoleStack -> HoleStack [ctor assoc id: nil]`. `< C | H1 H2 >` denotes C plugged into H1, then into
H2, and `< C | nil >` is C itself. A driver steps C alone
(`Step(C) => K`) and keeps the stack, so a step does not depend on the number of open holes. For a hole `H` of a
rule of R whose premise steps R (`heatcool.ml:open_hole`, `heatcool.ml:hole_stacks`):

- `H` stays open over an open term (`op _~>_ : KOpen H -> KOpen`, `ceq close(K-OPEN ~> H) = close(C') if c' :=
  close(K-OPEN)`) only if its rule reapplies (`hintd.ml:reapplies_with_block`): the rule output is its input with the
  premise-input variables replaced by the premise-output variables at the same places; those output variables are
  fresh, distinct, and of the same declared type as their inputs, and the input variables are distinct; every other
  premise is an `IfPr` that mentions none of these variables. A rule with `k_heatcool`, which is not a sequence
  context, also needs its execution premise to be its last premise: a premise after it is checked only by the
  cooling, which an open hole postpones (`test/non-wasm/heatcool-block-late-condition`). A sequence context checks its
  other premises in the heating. Otherwise `K-OPEN ~> H = close(K-OPEN) ~> H`.
- An open `H` is a `Hole`. The hole that one step leaves open moves onto the stack
  (`eq < K-OPEN ~> H | HS > = < K-OPEN | H HS >`), and the hole's cooling equation `c' ~> H = C'` is repeated on
  the stack (`eq < c' | H HS > = < C' | HS >`), with `ceq close(< C | H HS >) = close(< C' | HS >) if c' := C`.
- A block hole, whose premise input sequence is by itself a whole constructor argument in the conclusion's
  configuration sequence (exactly one such argument), stays open only if it also opens over a `ProperConfig`
  (`heatcool.ml:opens_block`): its rule has `k_heatcool_proper` and `k_proper` exists. Then also
  `op _~>_ : ProperConfig H -> KOpen`, `ceq close(K-PROPER ~> H) = close(C') if c' := K-PROPER`, and
  `eq < K-PROPER ~> H | HS > = < K-PROPER | H HS >`; the cooling plugs only an inner sequence of sort
  `NonProper<E>List` (`NPINSTR'*`, `heatcool.ml:nonproper_binding`).
- A premise of a rule of another relation on R (`Steps/trans` on `Step`) closes the returned term:
  `ceq K-CONT ~> H = ... if c' := close(K-CONT)`.

Variables keep their source names. A generated variable whose name a statement already uses gets a suffix (`VAL*-1`):
Maude identifies variables by name.

**What each hint assumes.** The hint chooses the lowering; the translator checks the shape of the hinted rule
itself and rejects a shape it cannot lower (`Unsupported`). It reads the other rules only to translate them (the
inner relation's rules become `identifyFocus` rules), not to decide whether a hint's assumption holds. The
assumptions below are part of each hint's contract, stated by whoever writes the hint; a wrong hint can lose states,
and checking them belongs to the hint analyzer:

- `k_heatcool` (no group): none beyond the shape. Every step cools.
- `k_heatcool "v_1 ... v_k"`: the context's conditions hold again when the context is applied to itself (nested
  application). `identifyFocus` merges nested applications into one, so a condition that does not compose this way
  (`|action_1*| = 1`) loses transitions.
- `k_heatcool_proper "v_1 ... v_k"`: the values to the left of the hole are values (`k_proper`); this is
  checked by sort. A block hole stays open only where its rule reapplies (above); otherwise it cools every step.
  An open block assumes that no other rule steps the configuration while the inner sequence is Proper
  (`test/non-wasm/heatcool-block-other-rule`, `heatcool-stack-other-rule` use `k_heatcool` because they break it).
- Sequence contexts of two relations on one configuration constructor with a `k_proper` sequence would declare
  the constructor with two `ProperConfig` codomains, and are rejected (`test/non-wasm/heatcool-two-relations`).

**State correspondence.** Every driver takes one step as one rule application whose condition runs the heating:

```maude
crl [step] : exec(< C | HS >) => exec(< K | HS >) if Step(C) => K .   --- K : KCont (wasm2maude/*-runtime.maude)
```

In the Kripke structure of a module, a state is an equivalence class of terms of the state kind modulo the equations,
and a transition is one application of a rule at some position of a state term (Maude manual §12.2). The argument of
`exec` is frozen (§5.3), so the only transition from `exec(S)` is `[step]` at the top. The heating, the
`identifyFocus` search, the inner rule, and the cooling happen inside the proof of its rewrite condition (§5.3), so
they are not transitions; the stack equations are equations. One transition is one `Step` of the configuration `C`
at the front; the open-hole conditions above are meant to make it one source `Step` of `close(S)`. This is a design
argument, not a proof.

`Steps` and `Eval_expr` call `Step` through their own heating rules inside rewrite conditions of initialization; the
context rules are rules of `Step`, so expressions with `LABEL_`, `HANDLER_`, `FRAME_` are stepped as well.

The equational K embedding of the context rules (context kept open in `kstate(R, K)`, closed bodies, heating and
cooling as equations) is an optimization of this baseline and is kept on the branch `opt/kstate-embedding`.

## k_heatcool: translation examples for the 8 rules

Below are the current source and the generated Maude statements (`translator/generated/output.maude`).
Declarations and most `identifyFocus` rules are omitted.

### 1. Step/pure

```spectec
rule Step/pure:
  z; instr*  ~>  z; instr'*
  -- Step_pure: instr* ~> instr'*
  hint(k_heatcool)
```

```maude
crl [step-pure-heat] : Step(Z ; INSTR*) => Step-pure(INSTR*) ~> hole-Step-pure(Z)
  if identifyFocusStep-pure(INSTR*) .
eq [step-pure-cool] : INSTR'* ~> hole-Step-pure(Z) = Z ; INSTR'* .

eq [focus-pure-nop] : identifyFocusStep-pure(NOP) = true .
```

`Step_pure` has no sequence context, so the start condition is `identifyFocusStep-pure` (relation `Step`, rule `pure`), one equation per `Step_pure` rule.

### 2. Step/read

```spectec
rule Step/read:
  z; instr*  ~>  z; instr'*
  -- Step_read: z; instr* ~> instr'*
  hint(k_heatcool)
```

```maude
crl [step-read-heat] : Step(Z ; INSTR*) => Step-read(Z ; INSTR*) ~> hole-Step-read(Z)
  if identifyFocusStep-read(Z ; INSTR*) .
eq [step-read-cool] : INSTR'* ~> hole-Step-read(Z) = Z ; INSTR'* .

eq [focus-read-local-get] : identifyFocusStep-read(Z ; LOCAL.GET(X-4)) = true .
```

### 3. Step/ctxt-instrs (sequence context)

```spectec
rule Step/ctxt-instrs:
  z; val* instr* instr_1*  ~>  z'; val* instr'* instr_1*
  -- Step: z; instr* ~> z'; instr'*
  -- if (val* =/= eps \/ instr_1* =/= eps)
  hint(k_heatcool_proper "val* instr* instr_1*") hint(substitution_partition) hint(partial_eval "2")
```

```maude
crl [step-ctxt-instrs-heat-1] : Step(Z ; (VALS+ (PINSTR INSTRS))) => Step(Z ; INSTR*) ~> hole-Step-ctxt-instrs(VAL*, INSTR_1*)
  if identifyFocus(Z, VALS+, PINSTR, INSTRS) => { VAL* | (Z ; INSTR*) | INSTR_1* }
    /\ _or_(VAL* =/= nil, INSTR_1* =/= nil) .
crl [step-ctxt-instrs-heat-2] : Step(Z ; (PINSTR INSTRS+)) => ...   --- VALS = nil, INSTRS nonempty
eq [step-ctxt-instrs-cool] : (Z' ; INSTR'*) ~> hole-Step-ctxt-instrs(VAL*, INSTR_1*) = Z' ; (VAL* (INSTR'* INSTR_1*)) .

op _~>_ : KOpen Hole-Step-ctxt-instrs -> KOpen [frozen (2)] .
ceq close(K-OPEN ~> hole-Step-ctxt-instrs(VAL*, INSTR_1*)) = close(Z' ; (VAL* (INSTR'* INSTR_1*)))
  if Z' ; INSTR'* := close(K-OPEN) .
subsort Hole-Step-ctxt-instrs < Hole .
eq < (K-OPEN ~> K-HOLE) | K-STACK > = < K-OPEN | (K-HOLE K-STACK) > .
eq < (Z' ; INSTR'*) | (hole-Step-ctxt-instrs(VAL*, INSTR_1*) K-STACK) > = < (Z' ; (VAL* (INSTR'* INSTR_1*))) | K-STACK > .
```

The group is `VALS PINSTR INSTRS`. Partitioning alone also produces
`step-ctxt-instrs-heat-3` for `Step(Z ; PINSTR)`. With `partial_eval "2"`, both
residuals in the second premise must be empty in that case, so the disjunction is
false and the translator omits that rule. Both other instances keep the full disjunction.
The rule reapplies and `instr*` is part of a concatenation (no block), so its hole
stays open over a `KOpen`. Some `identifyFocus` rules:

```maude
rl [focus-nop] : identifyFocus(Z, VAL*, NOP, INSTR_1*) => { VAL* | (Z ; NOP) | INSTR_1* } .
crl [focus-trap-instrs] : identifyFocus(Z, VAL*-1 VAL*, TRAP, INSTR* INSTR_1*)
    => { VAL*-1 | (Z ; (VAL* (TRAP INSTR*))) | INSTR_1* }
  if _or_(VAL* =/= nil, INSTR* =/= nil) .
crl [focus-block] : identifyFocus(Z, VAL*-1 VAL*, BLOCK(BT, INSTR*), INSTR_1*)
    => { VAL*-1 | (Z ; (VAL* BLOCK(BT, INSTR*))) | INSTR_1* }
  if M-3 := size(VAL*) /\ T_1* ->- nil  T_2* := blocktype-(Z, BT) /\ M-3 = size(T_1*) /\ N-3 := size(T_2*) .
rl [focus-ctxt-label] : identifyFocus(Z, VAL*, LABEL- N-3 { INSTR_0* } INSTR*, INSTR_1*)
    => { VAL* | (Z ; (LABEL- N-3 { INSTR_0* } INSTR*)) | INSTR_1* } .
```

`focus-nop` and `focus-trap-instrs` come from `Step_pure` rules through the bridge `Step/pure`, `focus-block` from a
`Step_read` rule through `Step/read`, and `focus-ctxt-label` from `Step/ctxt-label`.

### 4. Step/ctxt-label

```spectec
rule Step/ctxt-label:
  z; (LABEL_ n `{instr_0*} instr*)  ~>  z'; (LABEL_ n `{instr_0*} instr'*)
  -- Step: z; instr* ~> z'; instr'*
  hint(k_heatcool_proper "instr*")
```

```maude
crl [step-ctxt-label-heat] : Step(Z ; (LABEL- N-3 { INSTR_0* } (VALS (PINSTR INSTRS))))
    => Step(Z ; (VALS (PINSTR INSTRS))) ~> hole-Step-ctxt-label(INSTR_0*, N-3)
  if identifyFocusContext(Z, VALS, PINSTR, INSTRS) .
eq [step-ctxt-label-cool] : (Z' ; NPINSTR'*) ~> hole-Step-ctxt-label(INSTR_0*, N-3) = Z' ; (LABEL- N-3 { INSTR_0* } NPINSTR'*) .

op _~>_ : KOpen Hole-Step-ctxt-label -> KOpen [frozen (2)] .
op _~>_ : ProperConfig Hole-Step-ctxt-label -> KOpen [frozen (2)] .
ceq close(K-PROPER ~> hole-Step-ctxt-label(INSTR_0*, N-3)) = close(Z' ; (LABEL- N-3 { INSTR_0* } INSTR'*))
  if Z' ; INSTR'* := K-PROPER .
eq < (K-PROPER ~> K-HOLE-2) | K-STACK > = < K-PROPER | (K-HOLE-2 K-STACK) > .
eq < (Z' ; NPINSTR'*) | (hole-Step-ctxt-label(INSTR_0*, N-3) K-STACK) > = < (Z' ; (LABEL- N-3 { INSTR_0* } NPINSTR'*)) | K-STACK > .
```

`instr*` is the premise's input sequence, so the hint is no sequence context: it splits `instr*` into
`VALS PINSTR INSTRS`, and a body of values only is not heated. `instr*` is a whole argument of `LABEL_` (a block), so
the hole stays open while the body is a `ProperInstrList`, and cools only a `NonProperInstrList` body (`NPINSTR'*`).
The `KOpen` and stack equations are as in example 3.

### 5. Step/ctxt-handler

The same shape as ctxt-label (`k_heatcool_proper "instr*"`), with the hole `hole-Step-ctxt-handler(CATCH*, N-3)`.

### 6. Step/ctxt-frame

```spectec
rule Step/ctxt-frame:
  s; f; (FRAME_ n `{f'} instr*)  ~>  s'; f; (FRAME_ n `{f''} instr'*)
  -- Step: s; f'; instr* ~> s'; f''; instr'*
  hint(k_heatcool_proper "instr*")
```

```maude
crl [step-ctxt-frame-heat] : Step((S-2 ; F) ; (FRAME- N-3 { F' } (VALS (PINSTR INSTRS))))
    => Step((S-2 ; F') ; (VALS (PINSTR INSTRS))) ~> hole-Step-ctxt-frame(N-3, F)
  if identifyFocusContext(S-2 ; F', VALS, PINSTR, INSTRS) .
eq [step-ctxt-frame-cool] : ((S' ; F'') ; NPINSTR'*) ~> hole-Step-ctxt-frame(N-3, F) = (S' ; F) ; (FRAME- N-3 { F'' } NPINSTR'*) .
```

Heating switches to the inner frame `F'` and keeps the outer frame `F` in the hole. The hole opens as in ctxt-label:
`s`, `f'`, `instr*` become `s'`, `f''`, `instr'*` at the same places.

### 7. Steps/trans

```spectec
rule Steps/trans:
  z; instr*  ~>*  z''; instr''*
  -- Step: z; instr*  ~>  z'; instr'*
  -- Steps: z'; instr'*  ~>*  z''; instr''*
  hint(k_heatcool_proper "instr*")
```

```maude
crl [steps-trans-heat] : Steps(Z ; (VALS (PINSTR INSTRS))) => Step(Z ; (VALS (PINSTR INSTRS))) ~> hole-Steps-trans-Step
  if identifyFocusContext(Z, VALS, PINSTR, INSTRS) .
ceq [steps-trans-next] : K-CONT ~> hole-Steps-trans-Step = Steps(Z' ; INSTR'*) ~> hole-Steps-trans-Steps
  if Z' ; INSTR'* := close(K-CONT) .
eq [steps-trans-cool] : (Z'' ; INSTR''*) ~> hole-Steps-trans-Steps = Z'' ; INSTR''* .

rl Steps(Z ; INSTR*) => Z ; INSTR* .
```

Two execution premises give two holes. `Step` has a `k_heatcool_proper` sequence context, so the rule needs
`k_heatcool_proper "instr*"` (`heatcool.ml:start_condition`), and its `Step` premise closes the returned `KCont`.
`Steps/refl` is a plain rule.

### 8. Eval_expr

```spectec
rule Eval_expr:
  z; instr*  ~>*  z'; val*
  -- Steps: z; instr*  ~>*  z'; val*
  hint(k_heatcool)
```

```maude
crl [eval-expr-heat] : Eval-expr(Z, INSTR*) => Steps(Z ; INSTR*) ~> hole-Eval-expr
  if identifyFocusEval-expr(Z ; INSTR*) .
eq [eval-expr-cool] : (Z' ; VAL*) ~> hole-Eval-expr = tuple(Z' seq(VAL*)) .

eq [focus-eval-expr-refl] : identifyFocusEval-expr(Z ; INSTR*) = true .
```

The rule has no name, so its helper is named after the relation. The sort of `VAL*` is `ValList`, so only a value
result plugs.

### Supported scope and verification

Direct execution RulePrs, general conditions and bindings before and after execution, and chaining of multiple execution premises are supported. ElsePr and IterPr inside a hinted rule, rewrite-backed expressions, and a sequence context of a relation with parameters are currently explicitly Unsupported. An unsupported structure is not silently reverted to a plain rule. The supported scope of the existing list contexts is kept.

Wasm 1.0 and 2.0 hint 7 of these rules (they have no `Step/ctxt-handler`).

`$evalexprs`, `$evalglobals` in `4.4-execution.modules.spectec` are function definition clauses, so they are not included in the 8 relation rules above. They keep the existing translation and call the changed Eval_expr.

Translation and Maude load check:

```sh
dune build
dune exec bin/spec2maude.exe -- --builtins translator/builtins/core-ops.maude translator/builtins/vector-ops.maude translator/builtins/wasm-3.0-ops.maude translator/builtins/core.maude translator/builtins/vector.maude translator/builtins/wasm-3.0.maude
test/spectec_to_maude.sh
```

The commands above check source translation, comparison of generated files, and Maude load. They do not replace execution result checks, the full official suite, performance comparison, or a preservation proof of general search/LTL meaning. Execution and suite checks are described in [ARTIFACT.md](ARTIFACT.md).

## Forms needed by Wasm 1.0 and 2.0

These cases follow the IL meaning directly; none names a Wasm construct.

- Option alias `syntax mut = MUT?`: `typecheck(v, mut) = typecheck(v, iterOpt(MUT))` (`typd.ml:translate_alias`).
- An `IterPr` that determines an unbound generator source (`STORE .. -- (if numtype = Inn /\ ..)?` determines `Inn?`)
  uses the output helper in type and definition premises too; the body binds the output by equality, so it is a
  function. An `IterPr` over an execution premise (`(Eval_expr: z; expr ~>* z; val)*` in `$instantiate`) is a request
  rewritten by rules, one rule per element, so every result of each element is kept
  (`iter_helpers.ml:rewrite_premise_statements`, request sort `S-Iteration` above the result sort S).
- Arithmetic patterns: `e + k` and `e * k` with known k bind e to `sd(v, k)` (int: `v - k`) and `v quo k`, recursively,
  and recheck `e + k = v`; a relation input keeps its constructors and solves only such a field (`BR $(l+1)`,
  `$(n * 64 * $Ki) = |..|`).
- A premise `e_1 \/ .. \/ e_n` of an execution rule that binds a variable is split into rules `id-1` .. `id-n`, one per
  disjunct (`def.ml:disjunction_script`): a rewrite rule per disjunct has exactly the source rule's steps. Equations
  and hinted rules are not split.
- Typed lists share the prelude list operations, so index, slice, and update on them use the common equations.
- An `ElsePr` selection drops the case quantifiers that occur only in the dropped result checks.
- A definition whose result may be undefined needs `maude_kind` as in 3.0: in Wasm 1.0, `$initelem` and
  `$initdata` (an out-of-range segment update) are marked, so `$instantiate` has no result there. In Wasm 2.0,
  `$vextunop__` and `$vextbinop__` are marked, since their clauses do not cover every shape the syntax admits, and
  `$default_`, which has no clause for `BOT`. Wasm 2.0 `$vcvtop__` has the same three clauses as 3.0 and gets the same
  `maude_disjoint` hint and disjointness argument (its first clause contains shape constructions, whose case premises
  prevent stating its complement).
- `maude_subsort "instr"` on `val` is exact in 1.0 (values are `CONST`) and 3.0 (`instr` includes the
  administrative instructions). In 2.0 `val` contains `REF.FUNC_ADDR` and `REF.HOST_ADDR`, which are
  `admininstr` but not `instr`, so `val` is `maude_subsort "admininstr"`, and the values it shares with
  `instr` have the intersection sort `instr&val`.
- Two pattern bindings do not recheck the type of the bound variable: `(e!C).0` as a pattern binds `e` to
  `Ĉ(u)` without the case premise of `e`'s type (IL `MATCH-guess` needs `Ok_subst`), and an otherwise rule after a
  rule with a case premise inside a premise requires those case premises on its own inputs, which can only stop it
  when the predecessor's other premises already fail. In the Wasm 1.0–3.0 output the first binds only a `labelidx`
  whose range the input bounds, and the second adds only the shape check of 2.0 `vtestop-false`, which holds for
  every well-formed input.

## Upstream reports

Source problems found by translating Wasm 1.0–3.0 and running the official suites, all fixed upstream before the pinned
revision: [#2319](https://github.com/WebAssembly/spec/issues/2319) (shift amount of `$ishl_`/`$ishr_`),
[#2321](https://github.com/WebAssembly/spec/issues/2321) (wasm-2.0 `$vextunop__`/`$vextbinop__` only for `Inn`),
[#2322](https://github.com/WebAssembly/spec/pull/2322) (wasm-2.0 context rules), and
[#2320](https://github.com/WebAssembly/spec/pull/2320) (interpreter `return_call_ref`).
