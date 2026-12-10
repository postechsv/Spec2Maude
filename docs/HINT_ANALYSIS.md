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
(the `k_heatcool` family, `maude_assume`, `maude_trans`) are inputs, never added.

## Output

The output directory holds a copy of every input file (the inputs are not changed),
with each added hint written in its declaration, as a person would write it: a field
hint (`maude_map`, `maude_array`) after the field's type, a syntax hint before its
`=`, a relation or definition hint at the end of its header. A target declared
several times gets its hints at its first declaration.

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
