"""Strict AST zero-float auditor: asserts (float_literals, float_calls, float_imports) == (0, 0, 0)."""
import ast
import sys
from pathlib import Path

BANNED_CALLS = {"float", "complex", "np.float64", "np.float32", "np.complex128"}
BANNED_IMPORTS = {"numpy", "scipy", "math", "cmath", "mpmath", "decimal"}


def audit_file(path: Path):
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    float_lits = 0
    float_calls = 0
    bad_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in BANNED_CALLS:
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in ("float", "complex"):
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in BANNED_IMPORTS:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in BANNED_IMPORTS:
                bad_imports += 1
    return (float_lits, float_calls, bad_imports)


def main():
    targets = [Path(p) for p in sys.argv[1:]]
    if not targets:
        targets = [Path(__file__).resolve().parent / "verify_zero_float.py"]
    failed = False
    for t in targets:
        res = audit_file(t)
        print(f"AST({t.name}) = {res}")
        if res != (0, 0, 0):
            failed = True
    if failed:
        sys.exit(1)


if __name__ == "__main__":
    main()
