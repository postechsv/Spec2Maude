"""Check that `otherwise` is well defined in an IL dump (bin/il2json.exe).

`Formal/FromIL.lean` reads `otherwise` in rule k of a relation x as "no earlier rule of x
applies". That is not circular if the earlier rules do not depend on x, directly or through
other relations and definitions. Dependencies are over-approximated: every string in a
declaration that names a relation or a definition counts.
"""
import json
import sys


def decls(script):
    for d in script:
        if d[0] == "RecD":
            yield from decls(d[1])
        elif d[0] in ("RelD", "DecD"):
            yield d


def strings(node):
    if isinstance(node, str):
        yield node
    elif isinstance(node, list):
        for child in node:
            yield from strings(child)
    elif isinstance(node, dict):
        for child in node.values():
            yield from strings(child)


def check(path):
    ds = list(decls(json.load(open(path))))
    names = {d[1] for d in ds}
    deps = {}
    for d in ds:
        deps.setdefault(d[1], set()).update(names & set(strings(d[2:])))

    def reach(todo):
        seen = set()
        while todo:
            n = todo.pop()
            if n not in seen:
                seen.add(n)
                todo |= deps[n] - seen
        return seen

    total = bad = 0
    for d in ds:
        if d[0] != "RelD":
            continue
        rules = next(c for c in d[2:] if isinstance(c, list) and c and isinstance(c[0], list) and c[0][0] == "RuleD")\
            if '"ElsePr"' in json.dumps(d) else []
        for k, rule in enumerate(rules):
            if '"ElsePr"' in json.dumps(rule):
                total += 1
                if d[1] in reach(names & set(strings([r[2:] for r in rules[:k]]))):
                    bad += 1
                    print(f"  circular: {d[1]}/{rule[1]}")
    print(f"{path}: otherwise rules {total}, circular {bad}")
    return bad == 0


sys.exit(0 if all([check(p) for p in sys.argv[1:]]) else 1)
