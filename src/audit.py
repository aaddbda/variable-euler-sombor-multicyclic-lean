"""Audit declarations visible to importers and the set of axioms used by each."""
from pathlib import Path
import re
import subprocess
import sys
import tomllib

if not __debug__:
    raise SystemExit("Run without -O so all checks are enabled.")
modules = tomllib.loads(Path("lakefile.toml").read_text())["defaultTargets"]
assert set(Path(".").glob("*.lean")) == {Path(m + ".lean") for m in modules + ["Audit"]}
names = []
pattern = r"^(?:(?:noncomputable|public) )?(?:theorem|def|instance|lemma|abbrev) (\w+)"
for name in modules:
    s = Path(name + ".lean").read_text()
    assert not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|opaque|sorryAx)\b", s)
    namespace, = re.findall(r"^namespace (\w+)", s, re.M)
    items = re.findall(pattern, s, re.M)
    assert items
    names.extend(namespace + "." + i for i in items)
    print(name, len(items), "public declarations")
assert len(names) == len(set(names))
assert {"Bicyclic.margin", "Discount.large_degree", "P8.theorem1", "P8.theorem4"} <= set(names)
expected = "import Left\n" + "".join("#print axioms " + n + "\n" for n in names)
if sys.argv[1:] == ["--write"]:
    Path("Audit.lean").write_text(expected)
    sys.exit(0)
assert not sys.argv[1:]
assert expected == Path("Audit.lean").read_text(), "Audit.lean does not match the public sources"
r = subprocess.run(["lake", "env", "lean", "Audit.lean"], text=True, capture_output=True)
print(r.stdout, end="")
print(r.stderr, end="")
assert r.returncode == 0 and "warning:" not in r.stdout + r.stderr
allowed = {"Classical.choice", "propext", "Quot.sound"}
for name in names:
    matches = [line for line in r.stdout.splitlines() if line.startswith("'" + name + "' ")]
    assert len(matches) == 1, name
    line = matches[0]
    if line.endswith(" does not depend on any axioms"):
        continue
    assert "depends on axioms: [" in line and line.endswith("]"), line
    assert set(line.split("[")[-1][:-1].split(", ")) <= allowed, line
print("PASS", len(names), "public declarations")
