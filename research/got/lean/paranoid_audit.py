import json, sys, time
from pathlib import Path
sys.path.insert(0, str(Path.home()/'dev/harness-gate'))
import re, shutil, uuid
from gate.lean_verify import LakeBackend, declared_names, module_name
from gate.cli import DEFAULT_PROFILE
b = LakeBackend(profile=DEFAULT_PROFILE, timeout_s=3600)
lp = Path.home()/'dev/experiment-workspace/lean_proj'
out = Path(sys.argv[1])
res = {}
files = sorted(p for p in (lp/'Library').rglob('*.lean') if 'ctrl01' not in p.parts)
for p in files:
    rel = str(p.relative_to(lp))
    src = p.read_text()
    masked = re.sub(r'\bprivate(\s+(?:noncomputable\s+)?)(theorem|lemma|def|abbrev|instance)\b', r'private\1x\2', src)
    th, defs = declared_names(masked)
    if not th:
        res[rel] = 'no-public-theorems'; continue
    t = time.time()
    tag = f"_Audit_{uuid.uuid4().hex[:10]}"
    d = lp/'Work'/tag; d.mkdir(parents=True)
    try:
        (d/'Check.lean').write_text(src)
        mod = module_name(f"Work/{tag}/Check.lean")
        o = b._run_comparator(lp, mod, mod, th, defs)
    finally:
        shutil.rmtree(d, ignore_errors=True)
    res[rel] = o.status if o.status == 'ok' else f"{o.status}: {' | '.join(o.errors[:3])[:300]}"
    print(f"{rel}: {res[rel]} ({time.time()-t:.0f}s)", flush=True)
    out.write_text(json.dumps(res, indent=1, ensure_ascii=False))
print("DONE", sum(v=='ok' for v in res.values()), "ok of", len(res))
