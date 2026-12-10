# Hint analysis

`spec2maude analyze` (`analyzer/`) reads SpecTec and writes SpecTec with Maude hints:

```
spectec --analyze--> spectec + hints --spec2maude--> maude
```

It decides each hint from the elaborated IL of the spec (types, relations, rules,
definitions, and the hints already written), not from the translator's code. Each
added hint is printed with its reason:

- `proven`: the reason follows from the source.
- `ASSUMED`: the hint is needed for the translation but rests on a fact the
  analysis does not establish, which the reason names. These are the fixed
  `maude_assume` and `maude_trans` hints below.
- `choice`: the hint chooses how to translate, for speed, not what (`k_heatcool`).

`--strict` adds only proven hints. Then `k_heatcool`, `maude_assume`, and
`maude_trans` are the user's: they are read from the source and not checked, and
`identifyFocus` follows the sequence contexts the user's `k_heatcool` chooses.

The hints the analysis decides are checked against the source: the source copy
without them is analyzed, and a written hint that differs from the result is
reported (`the source has hint(X), the analysis gives hint(Y)`) and kept; the
result is not added beside it. Builtins (`hint(builtin)`) are written by hand in
`translator/builtins/`: their operators are declared there, with memberships where
a partial one has a result, which the analysis reads from the builtin files given
to it. A definition without clauses that those files give equations (`$utf8`) is
also written by hand, and its `maude_kind` is the user's; one without equations
(`$s33_to_u32`) has no result and gets `maude_kind`.

## Output

The output directory holds a copy of every input file (the inputs are not changed),
with each added hint written in its declaration, as a person would write it: a field
hint (`maude_map`, `maude_array`) after the field's type, a syntax hint before its
`=`, a relation or definition hint at the end of its header, a rule hint on its own
line after the rule's premises. A target declared several times gets its hints at its
first declaration.

## Criteria

### `maude_assume`, `maude_trans` (`analyzer/annotate.ml`, normal mode only)

A fixed list, added without analysis where its target exists and uses the named
relations, each marked `ASSUMED` with the fact it assumes:

- `Ref_ok/sub`: `maude_assume "Reftype_ok"` (the reference type is closed and
  well-formed, a type of a validated module or of a store instance);
- `Heaptype_sub/trans`: `maude_trans` over the abstract heap types and
  `maude_assume "Heaptype_ok"` (the intermediate heap type of a chain is one of them);
- `$instantiate`: `maude_assume "Module_ok" "Externaddr_ok"` (the module is valid and
  the external addresses match its imports).

### `k_heatcool` (`analyzer/rewrites.ml`, normal mode only)

- Every rule of an execution relation with an execution premise, unless it has an
  `otherwise` or iterated premise (noted; it stays a conditional rule).
- With a sequence context: a run of two or more sequence variables in one
  conclusion input sequence, holding exactly the input sequence of the execution
  premise (`Step/ctxt-instrs`: `"val* instr* instr_1*"`). The longest run is taken;
  a relation gets one only when exactly one of its rules has such a run.

### `maude_rule` (`analyzer/rewrites.ml`)

- A definition with a clause that has an execution premise (also inside an
  iteration), or that calls a `maude_rule` definition or a definition that chooses
  its result by membership (last premise `x <- e` binding the result); to a fixpoint.

### `maude_kind` (`analyzer/kind.ml`, `arith.ml`, `membership.ml`)

- A definition gets the hint unless the analysis shows that every input of its
  declared IL types has a result; to a fixpoint. The hint is the safe side: `~>`
  gives no sort to a term without a value, so a hint the analysis cannot avoid
  loses precision, not correctness, and the reason says what was not shown
  (`the analysis does not show that every input has a result: ...`).
  A definition without clauses or builtin equations has no result. The inputs are the values of the parameter types with
  their premises (`iN(N)`: `i <= 2^N - 1`); an argument outside them is treated as
  for a `->` operator.
- The clauses with one head are walked in order, with the facts known of the
  inputs that reach each clause: bounds from the parameter types and from case
  premises in the head (`sz` is 8, 16, 32 or 64; `EXTEND sz` of `unop_(Inn)` has
  `sz < $sizenn(Inn)`), and what earlier clauses leave. An ordering condition whose
  operands have values splits the inputs: those where it holds take the clause, the
  others go on with its negation (`$sat_u_`: `i < 0`, then `i > 2^N - 1`, then
  `otherwise` with `0 <= i <= 2^N - 1`). A condition that may have no value takes
  some inputs, and all go on. An `otherwise` clause takes every input left, as
  Maude `[owise]` does, also one whose earlier condition has no value (`$sat_s_` at
  `N = 0`). The head is covered when a clause takes every input left or the facts
  left are contradictory. An earlier clause without premises whose head has a
  literal where this head has a variable leaves the other values (`$idiv_`:
  `i_2 =/= 0`).
- A result may have no value at an index outside `[0, |xs|)`, a slice or update
  path, `e!`, an uncase of a type with several cases, a conversion to nat of a value
  that may be negative, a division by a value that may be 0, a nat subtraction of
  more than the minuend, a power of an integer with an exponent that may be
  negative, an iteration (or iterated premise) of a given length or over several
  lists, or a call that may have no result. The operands of an ordering that held have values
  (`$sat_s_`: `2^(N-1)` in the result after `i > 2^(N-1) - 1`); in Maude `==` and
  `or` may hold of a term without a value, so they do not count.
- Bounds are linear over atoms (variables, projections, lengths, powers `2^e`),
  and a value keeps several lower and upper bounds, symbolic and constant, so both
  `i_1 > i_2` (`$imin_`) and `2^(N'-1) <= 2^30` for `N' < 32` hold. A head that
  fails as it is is retried for each value of its finite-valued variables (`Inn`:
  `I32`, `I64`; `sx`: `U`, `S`; at most 64 combinations).
- A call of a definition that may have no result is instantiated: the callee's
  clause heads are matched against the arguments (a subtype pattern only against
  an argument of that subtype), its other variables get fresh names, and the
  clauses are walked under the caller's facts (`$relop_` calls `$ilt_($sizenn(Inn), ..)`; with `Inn = I32`, `$signed_(32,
  i)` has a result for `i < 2^32`). The range of a call is the bounds that the
  results of its clauses share (`$signed_(N', x)` lies in `[-2^(N'-1), 2^(N'-1))`).
- Builtins: the analysis reads the builtin files given to it. An operator declared
  with `->` always has a result; one declared with `~>` has a result at a call when
  one of its memberships applies: each pattern matches the argument (variable,
  number, `s _`, constructor, `A X B`) and each condition (`+ * ^ rem`, `size`,
  comparisons) holds by the facts at the call (`cmb extend--(MB_M, MB_N, U, MB_I) :
  Nat if MB_I < 2 ^ MB_N`). The sorts of membership variables are not checked:
  they are taken to be those of the IL parameter types. A builtin that no file
  declares is partial.
- Coverage (Maranget) takes the inputs that exist: a parameter whose type is a family
  of earlier parameters has the values of each instance (`$testop_` has no `F32`
  input); one whose type applies a family to a call of an earlier parameter
  (`lit_($cunpack(storagetype))`) exists only where the call has a clause; a call
  with a constructor or subtype argument passes only those values (`$size(V128)`).
- A value built by a case with premises (`iN`: `i < 2^N`) is not counted: the
  translator checks the premises and declares the definition with `~>` itself.
- Limits: a definition total only by a nonlinear fact gets the hint. In `$idiv_`
  and `$irem_` with `U`, `$truncz(i_1 / i_2)` is a nat because both operands are,
  and `i_1 - i_2 * $truncz(i_1 / i_2)` lies in `[0, i_2)` by the division
  identity; linear bounds give neither, so `$binop_`, which calls them, gets the
  hint, where the SpecTec sources leave it `->`.
  A definition with `def` parameters is noted instead (the translator takes no
  `maude_kind` there).

### `maude_sort`, `maude_subsort` (`analyzer/sorts.ml`)

- Sorted types: the element type `t` of every sequence component `t*` of an
  execution relation's type (relations with `~>` or `~>*`; aliases expanded), and
  the types the source already marks `maude_sort`.
- `maude_subsort "u"` on `t`: the least other sorted type `u` with `t <: u` in the
  IL subtype relation (`Il.Eval.sub_typ`), so every value of `t` is a value of `u`.
- Two incomparable sorted types may share values (in Wasm 2.0, `CONST` is both a
  `val` and an `instr`). The translator gives them their intersection sort
  (`instr&val`, [TRANSLATION.md](TRANSLATION.md)), so no edge is assumed.

### `maude_check`, `maude_compute` (`analyzer/relations.ml`)

- A relation without `~>` needs one when the translation reaches it: a premise of
  an execution rule, of a definition clause, or of a rule of a relation that needs
  one, unless that rule or definition assumes it (`maude_assume`).
- At each such premise, the variables bound so far are those of the inputs
  (conclusion inputs of a rule, arguments of a clause) and of the earlier premises.
  The relation is computed if some premise leaves a variable of its outputs (the
  arguments after its one `:` or `~~` marker) unbound, and checked otherwise.
- A computed relation must be functional. Proven when its rules other than a
  `maude_subsume` rule have pairwise clashing inputs (a different constructor or
  literal at one position) and bind no variable by membership; otherwise `ASSUMED`.

### `maude_subsume` (`analyzer/relations.ml`)

- A rule of a computed relation `R` that uses `R` on its own inputs (`R: in : o'`) and
  leaves its output `o` unbound: no premise computes it, a checked relation only
  checks it (3.0 `Ref_ok/sub`: `-- Ref_ok: s |- ref : rt'`, `-- Reftype_sub: {} |- rt' <: rt`).
  It is `R`'s check form, and the functionality proof leaves it out.
- A derivation that nests the rule gives no output beyond one use when the check `S`
  is transitive on the middle, the inner use's output, which satisfies the rule's other
  premises on `o` (`Reftype_ok`). Proven from `S`'s rules (`analyzer/transitive.ml`),
  two relations deep:
  - a rule `S(x, z) :- S(x, y), S(y, z), Q(y)` whose other premises `Q` hold of the
    middle by the known facts, which grow by inverting single-rule relations
    (`Heaptype_sub/trans` with `Heaptype_ok`, from `Reftype_ok`);
  - or every pair of rules, each use renamed apart and `NULL?` taken as `?()` and
    `?(NULL)`, either clashes on the middle or composes to a rule whose premises are
    premises of the pair or chain transitively (`Reftype_sub`: `nonnull`, `null`).
- Otherwise `ASSUMED` (`--strict` leaves it out). A relation with several such rules
  gets none (noted).

### `maude_map`, `maude_array` (`analyzer/stored.ml`)

- Candidates: the sequence fields `F t*` of the record types reachable from the
  execution relations' types (the execution state).
- A field gets a hint when every use in the source is one that the representation
  gives directly ([SUPPORT_AND_HINTS.md](SUPPORT_AND_HINTS.md)): `|e.F|`, `e.F[i]`,
  a record `{F e}` or update `e[.F = s]`, `e[.F[i : n] = s]`, copying into a field of
  the same kind; for a map also `e[.F[i] ..]` paths, `e[.F =++ s]`, `e.F ++ s` stored
  into a field, and a definition whose clauses all return `e.F` (it gets
  `maude_map`, and its calls must be such uses); for an array also `e.F[i : n]` and
  `e.F ++ 0^n` stored into a field.
- A premise `e = {.., F x*, ..}` states `x* = e.F`, so later uses of `x*` count as
  uses of `e.F`. A record pattern `{.., F p, ..}` whose `p` is not a variable (1.0
  `$growtable`: `REFS ?(a)*`) is matched against the stored sequence, which a map
  gives. Any other record pattern that binds a stored field outside `m = {F x*}` is
  not given (the translation would drop that definition's body).
- A map is the general representation. A field is an array when its element is a
  number type whose premises hold at 0 (an unstored cell is 0) and either the spec
  fills it with zeros (stores `0^n` or `s 0^n` into it) or a use needs an array (a
  slice read, which a map does not give).

### `identifyFocus` (`analyzer/focus.ml`)

- Only with a sequence context (a rule with `k_heatcool "v_1 ... v_k"`, a user hint).
  Focus rules: the rules of the context's inner relation other than contexts; a
  bridge (a rule whose only premise steps another execution relation) gives the
  rules of that relation instead.
- Matching a focus rule's input fixes where the focus starts and ends, except where
  its length is open: a part `val^n` whose `n` the input does not otherwise fix, and a
  part `x*` at the top of the sequence. The hint lists the premises that decide those
  lengths: the premise that binds such an `n` (`Step_read/block`:
  `-- if $blocktype_(z, bt) = t_1^m -> t_2^n`), a premise that checks such an `x*`
  without binding anything new (`Step_pure/trap-instrs`: `-- if val* =/= eps \/ instr* =/= eps`),
  and, transitively, the premises that bind the variables these use (`Step/call_ref-func`:
  the `Expand` premise uses `fi` from `-- if $s(z).FUNCS[a] = fi`). A later premise that
  only uses `n` does not decide it. Each is a condition of the rule, so proven.
- Duplicate foci. The translation merges focus rules that are equal up to renaming.
  Two other focus rules whose inputs overlap and whose kept premises may both hold
  give the same focus twice, each computing its conditions (`Step/call_ref-func` and
  `-hostfunc-res` with `"1 2"`). Their kept premises are extended by the fewest next
  premises in source order (and the premises binding their variables) until the two
  rules are equal up to renaming or exclusive (`-- if fi.CODE = FUNC ..` against
  `-- if fi.CODE = _HOSTFUNC hf`, after `$s(s; f) = s` and the same `fi`): call_ref
  `"1 2 3"`. Overlap is decided by unifying the inputs; a sequence with one open part
  is matched from both ends, and a sequence variable holds only its own element type.
  A pair that no next premises make equal or exclusive is left as it is: each rule
  gets its own focus rule (3.0 `return_call_ref-label` and `ctxt-label` both give
  the label as a focus).

### `maude_disjoint` (`analyzer/disjoint.ml`)

- Without the hint, a clause whose head may match an input of an earlier clause gets
  the complement of that clause. A definition gets the hint when some pair of clauses
  overlaps and every overlapping pair is proven exclusive: under the unifier of the
  two heads, a condition of one contradicts a condition of the other (`x < y` against
  `y <= x`, `=` against `=/=`, `x = c` against `x = c'` with clashing `c`, `c'`;
  `$signed_`), or `$f(a) = r` against `$g(a) = r'`, where every pair of clauses of `$f`
  and `$g` whose heads unify with `a` gives a result clashing with `r` or `r'`
  (`$vcvtop__`: `$halfop(..) = half` against `$zeroop(..) = ZERO`).
- Definitions with an `otherwise` clause or `builtin` do not get it.
