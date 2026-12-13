"""Wrap a harness result file into a namespaced Games/ module.
usage: package_result.py RESULT.lean OUT.lean NAMESPACE THEOREM_NAME [extra imports...]
Inserts `namespace NS` after the header (imports/opens), renames `theorem target` to THEOREM_NAME,
and closes the namespace. The statement text is kept verbatim."""
import sys, re
src, out, ns, thm = sys.argv[1:5]
extra = sys.argv[5:]
lines = open(src).read().splitlines()
i = 0
while i < len(lines) and (lines[i].startswith(("import", "open")) or not lines[i].strip()):
    i += 1
head, body = lines[:i], "\n".join(lines[i:])
body = re.sub(r"^theorem target :", f"theorem {thm} :", body, flags=re.M)
assert f"theorem {thm} :" in body
imports = [l for l in head if l.startswith("import")] + [f"import {e}" for e in extra]
opens = [l for l in head if l.startswith("open")]
txt = "\n".join(imports) + "\n\n" + "\n".join(opens) + f"\n\nnamespace {ns}\n\n" + body.rstrip() + f"\n\nend {ns}\n"
open(out, "w").write(txt)
print("wrote", out)
