# Hint analysis

`spec2maude analyze` (`analyzer/`) reads SpecTec and writes SpecTec with Maude hints:

```
spectec --analyze--> spectec + hints --spec2maude--> maude
```

It decides each hint from the elaborated IL of the spec (types, relations, rules,
definitions, and the hints already written), not from the translator's code. Each
added hint is printed with its reason. `proven` means the reason follows from the
source; `ASSUMED` means the hint is needed for the translation but rests on a fact
the analysis cannot establish, which the reason names. `--strict` adds only proven
hints, so its output may not translate where an assumption was needed.

Hints already in the source are kept and not added again. Hints the user chooses
(`k_heatcool`, `maude_assume`, `maude_trans`) are inputs, never added; `identifyFocus`
is added for the sequence contexts that a `k_heatcool` hint chooses.

## Output

The output directory holds a copy of every input file (the inputs are not changed),
with each added hint written in its declaration, as a person would write it: a field
hint (`maude_map`, `maude_array`) after the field's type, a syntax hint before its
`=`, a relation or definition hint at the end of its header, a rule hint on its own
line after the rule's premises. A target declared several times gets its hints at its
first declaration.

## Criteria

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
