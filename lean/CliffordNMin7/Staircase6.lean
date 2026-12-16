/-
  Staircase6.lean
  Pure-Init Lean 4.36.0 kernel-verified certificates (ZERO Mathlib, ZERO sorry,
  ZERO Classical.choice, ZERO native_decide) for:
  1. The 5 explicit 6-qubit CSS Lagrangian subgroups L_0..L_4 (each rank 6, pairwise
     symplectic-isotropic in F_2^{12}). Membership in ker(Phi) of all 614 mismatched
     6-qubit staircase permutations in C_3(6) is verified in scripts/verify_zero_float.py.
  2. Full symmetric uv-block rigidity (null(C1 + C2) = 0 on L[a, j, k] = L[a, k, j],
     WITHOUT assuming l_{j, j} = 0!) for (3, 3) and all 6 GL(4,2) orbit representatives
     at (4, 3). (The s <= 2 cases are proved universally for all r in ExteriorSyzygy.lean.)
  3. Exact arithmetic covering theorem: every pair (r, s) with r + s <= 6 satisfies
     r <= 3 or s <= 2, matching the universal vanishing regimes of ExteriorSyzygy.lean.
  4. Combined finite-certificate conjunction bundling the arithmetic covering, the 5
     CSS Lagrangians, symmetric uv-block rigidity at (3, 3) and all 6 (4, 3) orbits,
     and the 7-qubit witness U_7^* (with its conjugation to gottesmanMochon7).
-/

import CliffordNMin7.PhaseQuantization
import CliffordNMin7.ExteriorSyzygy
import CliffordNMin7.KleinQuadric7

namespace CliffordNMin7

-- ---------------------------------------------------------------------------
-- 1. The 5 explicit 6-qubit Lagrangian subgroups (rank 6, isotropic in F_2^12)
-- ---------------------------------------------------------------------------

def popParity12 (x : Nat) : Bool :=
  let a := x ^^^ (x >>> 8)
  let b := a ^^^ (a >>> 4)
  let c := b ^^^ (b >>> 2)
  let d := c ^^^ (c >>> 1)
  (d &&& 1) == 1

/-- Symplectic inner product on 6-qubit Pauli vectors packed as (xMask ||| (zMask <<< 6)). -/
def symp6 (u v : Nat) : Bool :=
  let ux := u &&& 63; let uz := (u >>> 6) &&& 63
  let vx := v &&& 63; let vz := (v >>> 6) &&& 63
  xor (popParity12 (ux &&& vz)) (popParity12 (uz &&& vx))

/-- Branching highest-bit finder on 24-bit integers (zero recursion!). -/
def highestBit24 (x : Nat) : Nat :=
  if x >= 65536 then
    if x >= 1048576 then
      if x >= 4194304 then (if x >= 8388608 then 23 else 22) else (if x >= 2097152 then 21 else 20)
    else
      if x >= 262144 then (if x >= 524288 then 19 else 18) else (if x >= 131072 then 17 else 16)
  else if x >= 256 then
    if x >= 4096 then
      if x >= 16384 then (if x >= 32768 then 15 else 14) else (if x >= 8192 then 13 else 12)
    else
      if x >= 1024 then (if x >= 2048 then 11 else 10) else (if x >= 512 then 9 else 8)
  else
    if x >= 16 then
      if x >= 64 then (if x >= 128 then 7 else 6) else (if x >= 32 then 5 else 4)
    else
      if x >= 4 then (if x >= 8 then 3 else 2) else (if x >= 2 then 1 else 0)

def addPivot24 (pivs : List (Nat × Nat)) (row : Nat) : List (Nat × Nat) :=
  let v := reduceRow pivs row
  if v == 0 then pivs else insertPivot (highestBit24 v) v pivs

def f2Rank24 (rows : List Nat) : Nat :=
  (rows.foldl addPivot24 []).length

def allPairwiseIsotropic6 : List Nat -> Bool
  | [] => true
  | u :: us => us.all (fun v => !symp6 u v) && allPairwiseIsotropic6 us

def isLagrangian6 (gens : List Nat) : Bool :=
  gens.length == 6 && f2Rank24 gens == 6 && allPairwiseIsotropic6 gens

/-- Pack a 6-qubit Pauli generator X^{xs} Z^{zs} as (xMask ||| (zMask <<< 6)). -/
def packP6 (xs zs : List Nat) : Nat :=
  let xm := xs.foldl (fun a i => a ||| (1 <<< i)) 0
  let zm := zs.foldl (fun a i => a ||| (1 <<< i)) 0
  xm ||| (zm <<< 6)

def lag6_0 : List Nat :=
  [packP6 [] [0], packP6 [] [1], packP6 [] [2, 3], packP6 [2, 3] [], packP6 [4] [], packP6 [5] []]

def lag6_1 : List Nat :=
  [packP6 [] [0], packP6 [] [1], packP6 [] [2], packP6 [] [3, 4], packP6 [3, 4] [], packP6 [5] []]

def lag6_2 : List Nat :=
  [packP6 [] [0], packP6 [] [1], packP6 [] [2, 4], packP6 [] [3], packP6 [2, 4] [], packP6 [5] []]

def lag6_3 : List Nat :=
  [packP6 [] [0], packP6 [] [1], packP6 [] [2, 4], packP6 [] [3, 4], packP6 [2, 3, 4] [], packP6 [5] []]

def lag6_4 : List Nat :=
  [packP6 [] [0], packP6 [] [1], packP6 [] [2, 3], packP6 [] [4], packP6 [2, 3] [], packP6 [5] []]

theorem five_6qubit_lagrangians_verified :
    isLagrangian6 lag6_0 && isLagrangian6 lag6_1 && isLagrangian6 lag6_2 &&
    isLagrangian6 lag6_3 && isLagrangian6 lag6_4 = true := by
  decide

-- ---------------------------------------------------------------------------
-- 2. Full symmetric uv-block rigidity (L[a, j, k] = L[a, k, j], NO l_{j,j}=0 assumption!)
-- ---------------------------------------------------------------------------

def evalQ4Bit (qm i j : Nat) : Bool :=
  if i == j then false else ((qm >>> pairIdx4 i j) &&& 1) == 1

def evalQ3Bit (qm i j : Nat) : Bool :=
  if i == j then false
  else
    let (a, b) := if i < j then (i, j) else (j, i)
    let idx := match a, b with | 0, 1 => 0 | 0, 2 => 1 | _, _ => 2
    ((qm >>> idx) &&& 1) == 1

/-- Variable index for symmetric pair (j, k) in 0..2: (0,0)->0, (0,1)->1, (0,2)->2, (1,1)->3, (1,2)->4, (2,2)->5. -/
def symIdx3 (j k : Nat) : Nat :=
  let (a, b) := if j <= k then (j, k) else (k, j)
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
  | 1, 1 => 3 | 1, 2 => 4 | _, _ => 5

def pairs4List : List (Nat × Nat) := [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]
def pairs3List : List (Nat × Nat) := [(0,1), (0,2), (1,2)]

/-- Full symmetric uv-block nullity at (r, s) = (4, 3): 24 unknowns L[a, j, k] = L[a, k, j]
    (a in 0..3, 6 symmetric pairs (j <= k)) subject ONLY to C2: sum_k l_{j,k} ^ (iota_a Q_k) = 0. -/
def symEllNullity43 (q0 q1 q2 : Nat) : Nat :=
  let qAt (k a b : Nat) : Bool :=
    match k with
    | 0 => evalQ4Bit q0 a b
    | 1 => evalQ4Bit q1 a b
    | _ => evalQ4Bit q2 a b
  let pivs := [0, 1, 2].foldl (fun ps0 j =>
    [0, 1, 2, 3].foldl (fun ps1 a =>
      pairs4List.foldl (fun ps2 (b, c) =>
        let row := [0, 1, 2].foldl (fun r k =>
          let r1 := if qAt k a c then r ^^^ (1 <<< (b * 6 + symIdx3 j k)) else r
          if qAt k a b then r1 ^^^ (1 <<< (c * 6 + symIdx3 j k)) else r1
        ) 0
        addPivot24 ps2 row
      ) ps1
    ) ps0
  ) []
  24 - pivs.length

/-- Full symmetric uv-block nullity at (r, s) = (3, 3): 18 unknowns L[a, j, k] = L[a, k, j]
    on Q = (e0^e1, e0^e2, e1^e2) = (1, 2, 4). -/
def symEllNullity33 : Nat :=
  let qAt (k a b : Nat) : Bool :=
    match k with
    | 0 => evalQ3Bit 1 a b
    | 1 => evalQ3Bit 2 a b
    | _ => evalQ3Bit 4 a b
  let pivs := [0, 1, 2].foldl (fun ps0 j =>
    [0, 1, 2].foldl (fun ps1 a =>
      pairs3List.foldl (fun ps2 (b, c) =>
        let row := [0, 1, 2].foldl (fun r k =>
          let r1 := if qAt k a c then r ^^^ (1 <<< (b * 6 + symIdx3 j k)) else r
          if qAt k a b then r1 ^^^ (1 <<< (c * 6 + symIdx3 j k)) else r1
        ) 0
        addPivot24 ps2 row
      ) ps1
    ) ps0
  ) []
  18 - pivs.length

theorem uv_block_rigidity_sym_r3_s3 : symEllNullity33 = 0 := by
  decide

set_option maxRecDepth 2048 in
theorem uv_block_rigidity_sym_43_orb0 : symEllNullity43 1 2 4 = 0 := by decide
set_option maxRecDepth 2048 in
theorem uv_block_rigidity_sym_43_orb1 : symEllNullity43 1 2 8 = 0 := by decide
set_option maxRecDepth 2048 in
theorem uv_block_rigidity_sym_43_orb2 : symEllNullity43 1 2 12 = 0 := by decide
set_option maxRecDepth 2048 in
theorem uv_block_rigidity_sym_43_orb3 : symEllNullity43 1 2 16 = 0 := by decide
set_option maxRecDepth 2048 in
theorem uv_block_rigidity_sym_43_orb4 : symEllNullity43 1 12 22 = 0 := by decide
set_option maxRecDepth 2048 in
theorem uv_block_rigidity_sym_43_orb5 : symEllNullity43 1 12 32 = 0 := by decide

theorem uv_block_rigidity_sym_all_43_orbits :
    symEllNullity43 1 2 4 = 0 ∧ symEllNullity43 1 2 8 = 0 ∧ symEllNullity43 1 2 12 = 0 ∧
    symEllNullity43 1 2 16 = 0 ∧ symEllNullity43 1 12 22 = 0 ∧ symEllNullity43 1 12 32 = 0 :=
  ⟨uv_block_rigidity_sym_43_orb0, uv_block_rigidity_sym_43_orb1, uv_block_rigidity_sym_43_orb2,
   uv_block_rigidity_sym_43_orb3, uv_block_rigidity_sym_43_orb4, uv_block_rigidity_sym_43_orb5⟩

-- ---------------------------------------------------------------------------
-- 3. Arithmetic Covering Theorem for n <= 6 (r + s <= 6 => r <= 3 or s <= 2)
-- ---------------------------------------------------------------------------

/-- Every shear parameter pair (r, s) with r + s <= 6 falls into one of the universally
    rigid and cohomology-vanishing regimes proved in ExteriorSyzygy.lean & Staircase6.lean:
    r <= 3 (covered by r <= 2 trivial + vanishing_H_r3_s3 + uv_block_rigidity_sym_r3_s3)
    or s <= 2 (covered by s = 0 trivial + uv_block_rigidity_s1/s2 + vanishing_H_s1/s2). -/
theorem all_le6_covered_by_vanishing (r s : Nat) (h : r + s <= 6) : r <= 3 ∨ s <= 2 := by
  omega

/-- Combined finite-certificate conjunction for the n_min = 7 threshold:
    1. Every (r, s) with r + s <= 6 satisfies r <= 3 or s <= 2.
    2. All 5 explicit 6-qubit CSS subgroups L_0..L_4 are genuine rank-6 isotropic subspaces.
    3. Full symmetric uv-block rigidity holds at (3, 3) and all 6 GL(4,2) orbits at (4, 3).
    4. U_7^* lies in C_3(7) \ SC(7) with dim ker(Phi) = 4 < 7 and conjugates to gottesmanMochon7. -/
theorem n_min_eq_seven_certificate :
    (∀ r s : Nat, r + s <= 6 -> r <= 3 ∨ s <= 2) ∧
    (isLagrangian6 lag6_0 && isLagrangian6 lag6_1 && isLagrangian6 lag6_2 &&
     isLagrangian6 lag6_3 && isLagrangian6 lag6_4 = true) ∧
    (symEllNullity33 = 0) ∧
    (symEllNullity43 1 2 4 = 0 ∧ symEllNullity43 1 2 8 = 0 ∧ symEllNullity43 1 2 12 = 0 ∧
     symEllNullity43 1 2 16 = 0 ∧ symEllNullity43 1 12 22 = 0 ∧ symEllNullity43 1 12 32 = 0) ∧
    (checkWitness7 U7star U7starInv = true) ∧
    ((cnotTriple7.comp (U7star.comp cnotTriple7)).beq gottesmanMochon7 = true) :=
  ⟨all_le6_covered_by_vanishing,
   five_6qubit_lagrangians_verified,
   uv_block_rigidity_sym_r3_s3,
   uv_block_rigidity_sym_all_43_orbits,
   u7_star_verified_in_C3_not_SC,
   u7_star_conjugate_gottesman_mochon⟩

end CliffordNMin7
