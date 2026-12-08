#!/usr/bin/env bash
# Check that every upstream formal IL rule (lean/upstream/il-semantics/*.spectec) has a
# `Formal.Holds` constructor of the same name, and vice versa, except the listed deviations.
# Name map: `Rel_name/RULE-x` -> `relName_RULE_x`; a rule without `/name` -> `relName`.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT

grep -hoE "^[[:space:]]*rule [A-Za-z_]+(/[A-Za-z0-9_'-]+)?" upstream/il-semantics/*.spectec \
  | sed -E 's/^[[:space:]]*rule //' \
  | awk -F/ '{
      n = split($1, p, "_"); r = tolower(substr(p[1],1,1)) substr(p[1],2)
      for (i = 2; i <= n; i++) r = r toupper(substr(p[i],1,1)) substr(p[i],2)
      if (NF > 1) { s = $2; gsub(/-/, "_", s); r = r "_" s }
      print r }' | sort > "$tmp/upstream"
lake build Spec2MaudeLean.Formal.Semantics >/dev/null
lake env lean Tools/FormalRules.lean | sort > "$tmp/lean"

# Expected differences (MAP.md §9): `<` upstream only, `>` Lean only.
cat > "$tmp/expected" <<'X'
< stepExpmatchPlain_OPT_good
< stepExpmatch_ITER_QUEST
< stepExp_ITER_QUEST
< stepExpmatchPlain_SUB_TUP
< stepPrems_ITER_QUEST_good
> stepArgmatch_plain_fail
> stepExp_CALL_builtin
> stepExpmatchPlain_OPT_good_none
> stepExpmatchPlain_OPT_good_some
> stepExpmatchPlain_neq
> stepExpmatch_ITER_QUEST_none
> stepExpmatch_ITER_QUEST_some
> stepExpmatch_plain_fail
> stepExp_ITER_QUEST_none
> stepExp_ITER_QUEST_some
> stepPrems_ITER_QUEST_good_none
> stepPrems_ITER_QUEST_good_some
X
diff "$tmp/upstream" "$tmp/lean" | grep -E '^[<>]' | sort > "$tmp/actual" || true
sort -o "$tmp/expected" "$tmp/expected"
echo "upstream rules: $(wc -l < "$tmp/upstream" | tr -d ' ')  Holds constructors: $(wc -l < "$tmp/lean" | tr -d ' ')"
if diff "$tmp/expected" "$tmp/actual"; then
  echo "OK: only the listed splits/gaps/omission differ"
else
  echo "FAIL: unexpected rule-name difference (above: < expected, > actual)"; exit 1
fi
