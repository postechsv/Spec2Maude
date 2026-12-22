"""Copy the .spectec files of SRC to DST without the optimization hints."""
import pathlib
import re
import sys

HINTS = ["k_heatcool_proper", "k_heatcool", "k_proper", "maude_result", "substitution_partition",
         "identifyFocus", "maude_memo", "maude_array", "maude_map"]
PATTERN = re.compile(r'[ \t]*hint\((?:%s)(?:\s+"[^"]*")*\s*\)' % "|".join(HINTS))

src, dst = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
dst.mkdir(parents=True, exist_ok=True)
removed = 0
for file in sorted(src.glob("*.spectec")):
    text, n = PATTERN.subn("", file.read_text())
    removed += n
    (dst / file.name).write_text(text)
print(f"{src.name}: removed {removed} optimization hints")
