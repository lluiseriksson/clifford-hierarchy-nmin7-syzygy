"""Full pytest -W error suite for Exterior Syzygy Cohomology and the Third Clifford Hierarchy."""
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def test_ast_zero_float():
    proc = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "check_ast_zero_float.py"), str(ROOT / "scripts" / "verify_zero_float.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "(0, 0, 0)" in proc.stdout


def test_zero_float_certificates():
    proc = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "verify_zero_float.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "ALL EXACT ZERO-FLOAT CERTIFICATES PASSED" in proc.stdout
    cert = json.loads((ROOT / "certs" / "exact_certificate.json").read_text(encoding="utf-8"))
    assert cert["gl4_2planes_total"] == 651
    assert cert["gl4_3planes_total"] == 1395
    assert cert["gl4_3planes_lagrangian"] == 135
    assert cert["gl4_3planes_nonlagrangian"] == 1260
    assert len(cert["n5_n6_z8_shear_audits"]) == 10
    assert all(a["dim_H"] == 0 and a["outside_Q"] == 0 and a["nonsym_M"] == 0 and a["block_violations"] == 0 for a in cert["n5_n6_z8_shear_audits"])
    sc = cert["staircase_6qubit_exhaustive"]
    assert sc["total_staircases"] == 1048576
    assert sc["total_in_C3_6"] == 6640
    assert sc["mismatch_free"] == 6026
    assert sc["mismatched"] == 614
    assert sc["failed"] == 0
    assert len(cert["witnesses_7qubit"]) == 4
    assert all(w["in_C3_7"] and (not w["is_semi_clifford"]) and w["dim_ker"] == 4 for w in cert["witnesses_7qubit"])
    assert cert["gottesman_mochon_identity_verified"] is True


def test_mpmath_iv_85dps():
    proc = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "verify_mpmath_iv.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "mpmath.iv 85-dps PASS: U7_star" in proc.stdout
    assert "mpmath.iv 85-dps PASS: U7_star_T0" in proc.stdout
