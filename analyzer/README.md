# Hint analyzer

`spec2maude analyze` reads a SpecTec spec and writes a copy with the Maude hints
that the spec itself determines. You then translate the copy as usual.

```
spectec --analyze--> spectec + hints --spec2maude--> maude
```

You do not have to write these hints by hand. The analyzer decides them from the
elaborated IL (types, relations, rules, definitions) and the builtin Maude files.
It never looks for Wasm-specific names.

## Run it

Wasm 3.0 (the `.maude` arguments are the builtin files of that version):

```sh
B=translator/builtins
dune exec bin/spec2maude.exe -- analyze -o /tmp/wasm-3.0-hints \
  $B/core-ops.maude $B/vector-ops.maude $B/wasm-3.0-ops.maude \
  $B/core.maude $B/vector.maude $B/wasm-3.0.maude \
  spectec/wasm-3.0
dune exec bin/spec2maude.exe -- -o /tmp/out/output.maude \
  --builtins $B/core-ops.maude $B/vector-ops.maude $B/wasm-3.0-ops.maude \
  $B/core.maude $B/vector.maude $B/wasm-3.0.maude \
  /tmp/wasm-3.0-hints/*.spectec
```

- Wasm 2.0: replace `wasm-3.0` with `wasm-2.0` everywhere.
- Wasm 1.0: use `wasm-1.0`, and leave out both `vector` files.

The input files are not changed. Each added hint goes into its declaration in the
copy, where a person would write it.

| Option | Effect |
|---|---|
| `-o DIR` | write the copy to `DIR` (required) |
| `--strict` | add only `proven` hints; `k_heatcool`, `maude_assume`, `maude_trans` are then left to you |

## Read the report

Each added hint is printed with its reason:

```
proven   def $idiv_ hint(maude_kind)
         the analysis does not show that every input has a result: ...
```

| Mark | Meaning |
|---|---|
| `proven` | the reason follows from the source |
| `ASSUMED` | needed by the translation, but rests on a fact the analyzer cannot prove; the reason names it |
| `choice` | chooses *how* to translate (speed), not *what* (`k_heatcool`) |
| `note` | something the analyzer did not turn into a hint, with why |

A hint you already wrote is checked, not duplicated. If yours differs from the
analysis, you see `the source has hint(X), the analysis gives hint(Y)`. Your hint
is kept.

## Hints it decides

| Hint | What it means | Module |
|---|---|---|
| `maude_sort`, `maude_subsort` | which types become Maude sorts, and their order | `sorts.ml` |
| `maude_check`, `maude_compute` | how a non-execution relation is translated (check vs compute) | `relations.ml` |
| `maude_subsume` | a recursive use of a computed relation adds no new output | `relations.ml`, `transitive.ml` |
| `maude_map`, `maude_array` | a store field is kept as a map or an array instead of a list | `stored.ml` |
| `maude_rule` | a definition is evaluated by rewriting, not equations | `rewrites.ml` |
| `k_heatcool` | heating/cooling lowering for a rule with an execution premise | `rewrites.ml` |
| `identifyFocus` | which premises decide where the focus of a sequence context is | `focus.ml` |
| `maude_kind` | a definition may have no result, so its operator is `~>` | `kind.ml`, `arith.ml`, `membership.ml` |
| `maude_disjoint` | the clauses of a definition exclude each other, so no complement conditions are added | `disjoint.ml` |
| `maude_assume`, `maude_trans` | a fixed list of assumptions (always `ASSUMED`) | `annotate.ml` |

`source.ml` loads the spec; `annotate.ml` runs the analyses, checks your hints,
and writes the copy.

## Principles

- **Only the source.** Facts come from the IL and the builtin `.maude` files
  (operator arrows, `mb`/`cmb`, equations), never from the translator's code or
  from Wasm names.
- **Safe when unsure.** If the analyzer cannot show something, it picks the
  choice that is still correct. For `maude_kind` that is `~>`: Maude then gives no
  sort to a term without a value. The cost is precision, not correctness.
- **Honest marks.** Anything not proven is `ASSUMED` and says what it assumes.
  `--strict` drops it.
- **Builtins are yours.** `hint(builtin)` definitions, and definitions without
  clauses that the builtin files implement (`$utf8`), keep your `maude_kind`. A
  definition with neither clauses nor equations (`$s33_to_u32`) gets `maude_kind`.

## Known limit

The arithmetic in `arith.ml` uses linear bounds only. A definition that is
total only by a nonlinear fact still gets `maude_kind`. Example: `$binop_` calls
`$idiv_`/`$irem_`, which need `i_2 * truncz(i_1 / i_2) <= i_1`, so `$binop_` becomes
`~>` while the SpecTec sources leave it `->`.

## More

The exact criteria for each hint are in
[docs/HINT_ANALYSIS.md](../docs/HINT_ANALYSIS.md).
