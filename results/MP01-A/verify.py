"""Clean local check of MP01-A. Python 3.10+, Coq 8.20.1, no package downloads."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
UNITS = ("Base Banach Weights Model Free FreeBridge Lattice Signed Harmonic "
         "Witness Cayley Whole Physical Bounds Updates Remainder Boundary "
         "Curvature Orbit Bridge Counterexample Direct Main").split()
EXPECTED = {
    "ClassicalDedekindReals.sig_not_dec",
    "ClassicalDedekindReals.sig_forall_dec",
    "FunctionalExtensionality.functional_extensionality_dep",
}

def check():
    sources = HERE / "proof"
    names = [u + ".v" for u in UNITS]
    listed = {p.name for p in sources.iterdir() if p.suffix == ".v"}
    if listed != set(names):
        raise RuntimeError("Unexpected or missing modules")
    for name in names:
        source = (sources / name).read_text(encoding="utf-8")
        markers = r"\b(Admitted|admit|Abort|Axiom|Axioms|Hypothesis|Parameter|Parameters|Unset|vm_cast_no_check|native_cast_no_check|Declare|Load)\b"
        if re.search(markers, source):
            raise RuntimeError("Review required for " + name)
    print("Source inventory checked. Modules", len(names), flush=True)
    env = os.environ.copy()
    env.pop("COQPATH", None)
    env.pop("ROCQPATH", None)
    with tempfile.TemporaryDirectory(prefix="mp01a-") as tmp:
        work = Path(tmp)
        for name in names:
            shutil.copyfile(sources / name, work / name)

        def run(*cmd):
            result = subprocess.run(cmd, cwd=work, env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                print(result.stdout)
                result.check_returncode()
            return result.stdout

        version = run("coqc", "--version")
        print(version.strip(), flush=True)
        if not re.search(r"\b8\.20\.1\b", version):
            raise RuntimeError("Use the checked toolchain, Coq 8.20.1")
        for name in names:
            out = run("coqc", "-q", name)
            print("PASS", name, flush=True)
        print(out, end="", flush=True)
        reports = out.split("Axioms:")[1:]
        if len(reports) != 2:
            raise RuntimeError("Expected two Print Assumptions reports")
        for r in reports:
            got = set(re.findall(r"(?m)^([A-Za-z0-9_'.]+)\s*:", r))
            if got != EXPECTED:
                raise RuntimeError("Unexpected printed assumptions: " + repr(got))
        print("Both assumption lists checked.", flush=True)
        run("coqchk", "-silent", "Main")
        print("PASS coqchk -silent Main (recursive)", flush=True)
        print("PASS Main.dimer_obstruction")
        print("PASS Main.not_eventually_interpolable")

if __name__ == "__main__":
    check()

