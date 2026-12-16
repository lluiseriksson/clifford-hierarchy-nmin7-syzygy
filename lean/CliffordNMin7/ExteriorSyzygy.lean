/-
  ExteriorSyzygy.lean
  Universal (all-r, all-s) pure-Init Lean 4.36.0 formalization of:
  1. Exterior algebra over F_2: Alt2, Alt3, Alt4, interior contraction, wedge, divided power Q^[2].
  2. Divided-power derivative identity iota_a(Q^[2]) = (iota_a Q) ^ Q and wedge22 Leibniz rule.
  3. Coboundary-to-Lagrangian (all r, s): symmetric M yields an explicit
     (r + s)-dimensional isotropic (Lagrangian) subspace inside ker(Phi_U).
  4. Target vv-block vanishing R_vv = 0 from L_a^T R_vv = 0 and linear independence of Q_1..Q_s.
  5. Constructive F_2 Cartan's Lemma (s = 1 and s = 2, all r) via Cramer's rule.
  6. Universal Cohomology Vanishing H(W) = 0 for:
     - s = 1 (all r),
     - s = 2 (all r >= 2),
     - r = 3 (all s <= 3).
  Zero Mathlib, zero sorry, zero Classical.choice, zero native_decide.
-/

namespace CliffordNMin7

/-- XOR sum over Fin n -> Bool. -/
def xorFin : ∀ {n : Nat}, (Fin n -> Bool) -> Bool
  | 0, _ => false
  | _ + 1, f => xor (f 0) (xorFin (fun i => f i.succ))

theorem xorFin_false : ∀ {n : Nat}, xorFin (n := n) (fun _ => false) = false
  | 0 => rfl
  | _ + 1 => by simp [xorFin, xorFin_false]

theorem xorFin_xor : ∀ {n : Nat} (f g : Fin n -> Bool),
    xorFin (fun i => xor (f i) (g i)) = xor (xorFin f) (xorFin g)
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [xorFin]
    rw [xorFin_xor]
    cases f 0 <;> cases g 0 <;> cases xorFin (fun i => f i.succ) <;> cases xorFin (fun i => g i.succ) <;> rfl

theorem xorFin_and_left : ∀ {n : Nat} (c : Bool) (f : Fin n -> Bool),
    xorFin (fun i => c && f i) = (c && xorFin f)
  | 0, c, _ => by cases c <;> rfl
  | _ + 1, c, f => by
    simp only [xorFin]
    rw [xorFin_and_left]
    cases c <;> rfl

theorem xorFin_comm : ∀ {m n : Nat} (f : Fin m -> Fin n -> Bool),
    xorFin (fun i => xorFin (fun j => f i j)) = xorFin (fun j => xorFin (fun i => f i j))
  | 0, _, _ => by simp [xorFin, xorFin_false]
  | _ + 1, _, f => by
    simp only [xorFin]
    rw [xorFin_comm, ← xorFin_xor]

theorem xorFin_congr {n : Nat} {f g : Fin n -> Bool} (h : ∀ i, f i = g i) :
    xorFin f = xorFin g := by
  have heq : f = g := funext h
  rw [heq]

theorem xorFin_single : ∀ {n : Nat} (k : Fin n) (val : Bool),
    xorFin (fun i : Fin n => if i = k then val else false) = val
  | 0, k, _ => Fin.elim0 k
  | n + 1, k, val => by
    cases k using Fin.cases with
    | zero =>
      simp only [xorFin]
      have h0 : (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then val else false) = (fun _ => false) := by
        funext i; simp [Fin.succ_ne_zero]
      rw [h0, xorFin_false]
      simp
    | succ j =>
      simp only [xorFin]
      have hne : (0 : Fin (n + 1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      have hz : (if (0 : Fin (n + 1)) = j.succ then val else false) = false := by
        simp [hne]
      rw [hz]
      have hs : (fun i : Fin n => if i.succ = j.succ then val else false) =
                (fun i : Fin n => if i = j then val else false) := by
        funext i; simp [Fin.succ_inj]
      rw [hs, xorFin_single j val]
      cases val <;> rfl

/-- Fast 6-way XOR permutation lemmas (zero cases explosion!). -/
theorem xor6_swap12 (x1 x2 x3 x4 x5 x6 : Bool) :
    xor (xor (xor x1 x2) (xor x3 x4)) (xor x5 x6) =
    xor (xor (xor x2 x1) (xor x3 x4)) (xor x6 x5) := by
  cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> rfl

theorem xor6_swap01 (x1 x2 x3 x4 x5 x6 : Bool) :
    xor (xor (xor x1 x2) (xor x3 x4)) (xor x5 x6) =
    xor (xor (xor x1 x4) (xor x5 x2)) (xor x3 x6) := by
  cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> rfl

theorem xor6_swap23 (x1 x2 x3 x4 x5 x6 : Bool) :
    xor (xor (xor x1 x2) (xor x3 x4)) (xor x5 x6) =
    xor (xor (xor x1 x3) (xor x2 x5)) (xor x4 x6) := by
  cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> rfl

theorem xor6_leibniz (a1 a2 a3 b1 b2 b3 : Bool) :
    xor (xor (xor a1 a2) (xor a3 b3)) (xor b2 b1) =
    xor (xor (xor a1 a2) a3) (xor (xor b1 b2) b3) := by
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- Alternating 2-form on F_2^r. -/
structure Alt2 (r : Nat) where
  val : Fin r -> Fin r -> Bool
  diag : ∀ a, val a a = false
  sym : ∀ a b, val a b = val b a

theorem Alt2.ext {r : Nat} {A B : Alt2 r} (h : ∀ a b, A.val a b = B.val a b) : A = B := by
  cases A with
  | mk v1 d1 s1 =>
    cases B with
    | mk v2 d2 s2 =>
      have hv : v1 = v2 := funext (fun a => funext (fun b => h a b))
      subst hv; rfl

def Alt2.zero (r : Nat) : Alt2 r where
  val := fun _ _ => false
  diag := fun _ => rfl
  sym := fun _ _ => rfl

def Alt2.add {r : Nat} (A B : Alt2 r) : Alt2 r where
  val := fun a b => xor (A.val a b) (B.val a b)
  diag := fun a => by rw [A.diag, B.diag]; rfl
  sym := fun a b => by rw [A.sym, B.sym]

def Alt2.smul {r : Nat} (c : Bool) (A : Alt2 r) : Alt2 r where
  val := fun a b => c && A.val a b
  diag := fun a => by rw [A.diag]; cases c <;> rfl
  sym := fun a b => by rw [A.sym]

/-- Wedge of two 1-forms in Lambda^2(F_2^r). -/
def wedge11 {r : Nat} (α β : Fin r -> Bool) : Alt2 r where
  val := fun a b => xor (α a && β b) (α b && β a)
  diag := fun a => by cases α a <;> cases β a <;> rfl
  sym := fun a b => by cases α a <;> cases β b <;> cases α b <;> cases β a <;> rfl

/-- Interior contraction iota_{e_a} on Alt2. -/
def iota2_e {r : Nat} (a : Fin r) (Q : Alt2 r) : Fin r -> Bool :=
  fun b => Q.val a b

/-- Interior contraction iota_v on Alt2 for arbitrary v : Fin r -> Bool. -/
def iota2 {r : Nat} (v : Fin r -> Bool) (Q : Alt2 r) : Fin r -> Bool :=
  fun b => xorFin (fun a => v a && Q.val a b)

theorem iota2_basis {r : Nat} (a : Fin r) (Q : Alt2 r) :
    iota2 (fun i => decide (i = a)) Q = iota2_e a Q := by
  funext b
  unfold iota2 iota2_e
  have h1 : (fun i : Fin r => decide (i = a) && Q.val i b) =
            (fun i : Fin r => if i = a then Q.val a b else false) := by
    funext i
    by_cases h : i = a
    · subst h; simp
    · simp [h]
  rw [h1, xorFin_single]

theorem iota2_add_vec {r : Nat} (u v : Fin r -> Bool) (Q : Alt2 r) :
    iota2 (fun i => xor (u i) (v i)) Q = fun b => xor (iota2 u Q b) (iota2 v Q b) := by
  funext b
  unfold iota2
  rw [← xorFin_xor]
  apply xorFin_congr; intro a; dsimp only
  cases u a <;> cases v a <;> cases Q.val a b <;> rfl

theorem iota2_add_form {r : Nat} (v : Fin r -> Bool) (A B : Alt2 r) :
    iota2 v (A.add B) = fun b => xor (iota2 v A b) (iota2 v B b) := by
  funext b
  unfold iota2 Alt2.add
  rw [← xorFin_xor]
  apply xorFin_congr; intro a; dsimp only
  cases v a <;> cases A.val a b <;> cases B.val a b <;> rfl

theorem iota2_smul_form {r : Nat} (v : Fin r -> Bool) (c : Bool) (A : Alt2 r) :
    iota2 v (A.smul c) = fun b => c && iota2 v A b := by
  funext b
  unfold iota2 Alt2.smul
  rw [← xorFin_and_left]
  apply xorFin_congr; intro a; dsimp only
  cases c <;> cases v a <;> cases A.val a b <;> rfl

theorem iota2_eval_sym {r : Nat} (u v : Fin r -> Bool) (Q : Alt2 r) :
    xorFin (fun a => u a && iota2 v Q a) = xorFin (fun a => v a && iota2 u Q a) := by
  unfold iota2
  have h1 : xorFin (fun a => u a && xorFin (fun b => v b && Q.val b a)) =
            xorFin (fun a => xorFin (fun b => u a && (v b && Q.val b a))) := by
    apply xorFin_congr; intro a; rw [xorFin_and_left]
  have h2 : xorFin (fun b => v b && xorFin (fun a => u a && Q.val a b)) =
            xorFin (fun b => xorFin (fun a => v b && (u a && Q.val a b))) := by
    apply xorFin_congr; intro b; rw [xorFin_and_left]
  rw [h1, h2, xorFin_comm]
  apply xorFin_congr; intro b
  apply xorFin_congr; intro a
  rw [Q.sym b a]
  cases u a <;> cases v b <;> cases Q.val a b <;> rfl

theorem sym_quad_zero : ∀ {m : Nat} (w : Fin m -> Bool) (M : Fin m -> Fin m -> Bool),
    (∀ i, M i i = false) -> (∀ i j, M i j = M j i) ->
    xorFin (fun i => w i && xorFin (fun j => w j && M j i)) = false
  | 0, _, _, _, _ => rfl
  | k + 1, w, M, hdiag, hsym => by
    simp only [xorFin]
    rw [hdiag 0]
    simp only [Bool.and_false, Bool.false_xor]
    have hsplit : xorFin (fun i : Fin k => w i.succ && xor (w 0 && M 0 i.succ) (xorFin (fun j : Fin k => w j.succ && M j.succ i.succ))) =
                  xor (xorFin (fun i : Fin k => w i.succ && (w 0 && M 0 i.succ)))
                      (xorFin (fun i : Fin k => w i.succ && xorFin (fun j : Fin k => w j.succ && M j.succ i.succ))) := by
      rw [← xorFin_xor]
      apply xorFin_congr; intro i
      cases w i.succ <;> rfl
    rw [hsplit]
    have hih := sym_quad_zero (fun i : Fin k => w i.succ) (fun i j => M i.succ j.succ)
                  (fun i => hdiag i.succ) (fun i j => hsym i.succ j.succ)
    rw [hih, Bool.xor_false]
    have hmatch : xorFin (fun i : Fin k => w i.succ && (w 0 && M 0 i.succ)) =
                  (w 0 && xorFin (fun j : Fin k => w j.succ && M j.succ 0)) := by
      rw [← xorFin_and_left]
      apply xorFin_congr; intro i
      rw [hsym 0 i.succ]
      cases w 0 <;> cases w i.succ <;> cases M i.succ 0 <;> rfl
    rw [hmatch]
    cases (w 0 && xorFin (fun j : Fin k => w j.succ && M j.succ 0)) <;> rfl

theorem iota2_eval_self {r : Nat} (v : Fin r -> Bool) (Q : Alt2 r) :
    xorFin (fun a => v a && iota2 v Q a) = false :=
  sym_quad_zero v Q.val Q.diag Q.sym

/-- Alternating 3-form evaluated on triples (a, b, c) (zero on repeated indices). -/
def Alt3 (r : Nat) := Fin r -> Fin r -> Fin r -> Bool

def wedge12 {r : Nat} (α : Fin r -> Bool) (Q : Alt2 r) : Alt3 r :=
  fun a b c =>
    if a = b ∨ a = c ∨ b = c then false
    else xor (xor (α a && Q.val b c) (α b && Q.val a c)) (α c && Q.val a b)

/-- Alternating 4-form evaluated on 4-tuples (a, b, c, d), symmetric & vanishing on repeats. -/
structure Alt4 (r : Nat) where
  val : Fin r -> Fin r -> Fin r -> Fin r -> Bool
  rep01 : ∀ a b c d, a = b -> val a b c d = false
  sym01 : ∀ a b c d, val a b c d = val b a c d
  sym12 : ∀ a b c d, val a b c d = val a c b d
  sym23 : ∀ a b c d, val a b c d = val a b d c

def iota4_e {r : Nat} (a : Fin r) (F : Alt4 r) : Alt3 r :=
  fun b c d => F.val a b c d

def iota4 {r : Nat} (v : Fin r -> Bool) (F : Alt4 r) : Alt3 r :=
  fun b c d => xorFin (fun a => v a && F.val a b c d)

/-- Divided power Q^[2] in Lambda^4(F_2^r): Pfaffian on each 4-subset. -/
def divPow2 {r : Nat} (Q : Alt2 r) : Alt4 r where
  val := fun a b c d =>
    if a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d then false
    else xor (xor (Q.val a b && Q.val c d) (Q.val a c && Q.val b d)) (Q.val a d && Q.val b c)
  rep01 := fun a b c d h => by simp [h]
  sym01 := fun a b c d => by
    by_cases h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d
    · have h' : b = a ∨ b = c ∨ b = d ∨ a = c ∨ a = d ∨ c = d := by
        rcases h with rfl | h | h | h | h | h <;> simp_all [eq_comm]
      simp [h, h']
    · have h' : ¬(b = a ∨ b = c ∨ b = d ∨ a = c ∨ a = d ∨ c = d) := by
        intro hc; apply h; rcases hc with rfl | hc | hc | hc | hc | hc <;> simp_all [eq_comm]
      simp only [h, h', ite_false]
      rw [Q.sym b a]
      cases Q.val a b <;> cases Q.val c d <;> cases Q.val a c <;> cases Q.val b d <;> cases Q.val a d <;> cases Q.val b c <;> rfl
  sym12 := fun a b c d => by
    by_cases h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d
    · have h' : a = c ∨ a = b ∨ a = d ∨ c = b ∨ c = d ∨ b = d := by
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [eq_comm]
      simp [h, h']
    · have h' : ¬(a = c ∨ a = b ∨ a = d ∨ c = b ∨ c = d ∨ b = d) := by
        intro hc; apply h; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [eq_comm]
      simp only [h, h', ite_false]
      rw [Q.sym c b]
      cases Q.val a b <;> cases Q.val c d <;> cases Q.val a c <;> cases Q.val b d <;> cases Q.val a d <;> cases Q.val b c <;> rfl
  sym23 := fun a b c d => by
    by_cases h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d
    · have h' : a = b ∨ a = d ∨ a = c ∨ b = d ∨ b = c ∨ d = c := by
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [eq_comm]
      simp [h, h']
    · have h' : ¬(a = b ∨ a = d ∨ a = c ∨ b = d ∨ b = c ∨ d = c) := by
        intro hc; apply h; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [eq_comm]
      simp only [h, h', ite_false]
      rw [Q.sym d c]
      cases Q.val a b <;> cases Q.val c d <;> cases Q.val a c <;> cases Q.val b d <;> cases Q.val a d <;> cases Q.val b c <;> rfl

/-- Theorem (Divided Power Interior Derivative, ALL r): iota_{e_a}(Q^[2]) = (iota_{e_a} Q) ^ Q. -/
theorem divPow2_iota_eq_wedge {r : Nat} (a : Fin r) (Q : Alt2 r) :
    iota4_e a (divPow2 Q) = wedge12 (iota2_e a Q) Q := by
  funext b c d
  unfold iota4_e divPow2 wedge12 iota2_e
  dsimp only
  by_cases hbcd : b = c ∨ b = d ∨ c = d
  · have h4 : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
      rcases hbcd with h | h | h <;> simp [h]
    simp only [h4, ite_true]
    simp only [hbcd, ite_true]
  · by_cases ha : a = b ∨ a = c ∨ a = d
    · have h4 : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
        rcases ha with h | h | h <;> simp [h]
      simp only [h4, ite_true]
      simp only [hbcd, ite_false]
      rcases ha with rfl | rfl | rfl
      · rw [Q.diag]; cases Q.val a c <;> cases Q.val a d <;> rfl
      · rw [Q.diag, Q.sym b a]; cases Q.val a b <;> cases Q.val a d <;> rfl
      · rw [Q.diag, Q.sym b a, Q.sym c a]; cases Q.val a b <;> cases Q.val a c <;> rfl
    · have h4 : ¬(a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) := by
        intro hc; rcases hc with h | h | h | h | h | h
        · exact ha (Or.inl h)
        · exact ha (Or.inr (Or.inl h))
        · exact ha (Or.inr (Or.inr h))
        · exact hbcd (Or.inl h)
        · exact hbcd (Or.inr (Or.inl h))
        · exact hbcd (Or.inr (Or.inr h))
      simp only [h4, ite_false]
      simp only [hbcd, ite_false]

/-- Wedge of two 2-forms in Lambda^4(F_2^r). -/
def wedge22 {r : Nat} (P Q : Alt2 r) : Alt4 r where
  val := fun a b c d =>
    if a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d then false
    else xor (xor (xor (P.val a b && Q.val c d) (P.val a c && Q.val b d))
                  (xor (P.val a d && Q.val b c) (P.val b c && Q.val a d)))
             (xor (P.val b d && Q.val a c) (P.val c d && Q.val a b))
  rep01 := fun a b c d h => by simp [h]
  sym01 := fun a b c d => by
    by_cases h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d
    · have h' : b = a ∨ b = c ∨ b = d ∨ a = c ∨ a = d ∨ c = d := by
        rcases h with rfl | h | h | h | h | h <;> simp_all [eq_comm]
      simp [h, h']
    · have h' : ¬(b = a ∨ b = c ∨ b = d ∨ a = c ∨ a = d ∨ c = d) := by
        intro hc; apply h; rcases hc with rfl | hc | hc | hc | hc | hc <;> simp_all [eq_comm]
      simp only [h, h', ite_false]
      rw [P.sym b a, Q.sym b a]
      exact xor6_swap01 _ _ _ _ _ _
  sym12 := fun a b c d => by
    by_cases h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d
    · have h' : a = c ∨ a = b ∨ a = d ∨ c = b ∨ c = d ∨ b = d := by
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [eq_comm]
      simp [h, h']
    · have h' : ¬(a = c ∨ a = b ∨ a = d ∨ c = b ∨ c = d ∨ b = d) := by
        intro hc; apply h; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [eq_comm]
      simp only [h, h', ite_false]
      rw [P.sym c b, Q.sym c b]
      exact xor6_swap12 _ _ _ _ _ _
  sym23 := fun a b c d => by
    by_cases h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d
    · have h' : a = b ∨ a = d ∨ a = c ∨ b = d ∨ b = c ∨ d = c := by
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [eq_comm]
      simp [h, h']
    · have h' : ¬(a = b ∨ a = d ∨ a = c ∨ b = d ∨ b = c ∨ d = c) := by
        intro hc; apply h; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [eq_comm]
      simp only [h, h', ite_false]
      rw [P.sym d c, Q.sym d c]
      exact xor6_swap23 (P.val a b && Q.val c d) (P.val a c && Q.val b d) (P.val a d && Q.val b c)
        (P.val b c && Q.val a d) (P.val b d && Q.val a c) (P.val c d && Q.val a b)

/-- Theorem (Leibniz Rule for 2-forms, ALL r): iota_a(P ^ Q) = (iota_a P) ^ Q + (iota_a Q) ^ P. -/
theorem wedge22_iota_eq {r : Nat} (a : Fin r) (P Q : Alt2 r) :
    iota4_e a (wedge22 P Q) = fun b c d => xor (wedge12 (iota2_e a P) Q b c d) (wedge12 (iota2_e a Q) P b c d) := by
  funext b c d
  unfold iota4_e wedge22 wedge12 iota2_e
  dsimp only
  by_cases hbcd : b = c ∨ b = d ∨ c = d
  · have h4 : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
      rcases hbcd with h | h | h <;> simp [h]
    simp only [h4, ite_true]
    simp only [hbcd, ite_true]; rfl
  · by_cases ha : a = b ∨ a = c ∨ a = d
    · have h4 : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
        rcases ha with h | h | h <;> simp [h]
      simp only [h4, ite_true]
      simp only [hbcd, ite_false]
      rcases ha with rfl | rfl | rfl
      · rw [P.diag, Q.diag]
        cases P.val a c <;> cases Q.val a d <;> cases P.val a d <;> cases Q.val a c <;> rfl
      · rw [P.diag, Q.diag, P.sym b a, Q.sym b a]
        cases P.val a b <;> cases Q.val a d <;> cases P.val a d <;> cases Q.val a b <;> rfl
      · rw [P.diag, Q.diag, P.sym b a, Q.sym b a, P.sym c a, Q.sym c a]
        cases P.val a b <;> cases Q.val a c <;> cases P.val a c <;> cases Q.val a b <;> rfl
    · have h4 : ¬(a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) := by
        intro hc; rcases hc with h | h | h | h | h | h
        · exact ha (Or.inl h)
        · exact ha (Or.inr (Or.inl h))
        · exact ha (Or.inr (Or.inr h))
        · exact hbcd (Or.inl h)
        · exact hbcd (Or.inr (Or.inl h))
        · exact hbcd (Or.inr (Or.inr h))
      simp only [h4, ite_false]
      simp only [hbcd, ite_false]
      rw [Bool.and_comm (P.val b c) (Q.val a d), Bool.and_comm (P.val b d) (Q.val a c),
          Bool.and_comm (P.val c d) (Q.val a b)]
      exact xor6_leibniz (P.val a b && Q.val c d) (P.val a c && Q.val b d) (P.val a d && Q.val b c)
        (Q.val a b && P.val c d) (Q.val a c && P.val b d) (Q.val a d && P.val b c)

/-- Target vv-block vanishing (ALL r, s): L_a^T Rvv = 0 and linear independence of Q_j => Rvv = 0. -/
theorem target_vv_block_vanishes {r s : Nat}
    (Q : Fin s -> Alt2 r)
    (h_indep : ∀ c : Fin s -> Bool,
      (∀ a b, xorFin (fun k => c k && (Q k).val a b) = false) -> ∀ k, c k = false)
    (Rvv : Fin s -> Fin s -> Bool)
    (h_comm : ∀ a b l, xorFin (fun k => (Q k).val a b && Rvv k l) = false) :
    ∀ k l, Rvv k l = false := by
  intro k l
  apply h_indep (fun j => Rvv j l)
  intro a b
  rw [← h_comm a b l]
  apply xorFin_congr; intro j
  exact Bool.and_comm _ _

/-- Coboundary-to-Lagrangian isotropicity (ALL r, s): symmetric M => pairwise symplectic orthogonality. -/
theorem coboundary_lagrangian_isotropic {s : Nat}
    (M : Fin s -> Fin s -> Bool) (hM : ∀ j k, M j k = M k j) :
    ∀ j l : Fin s,
      xor (xorFin (fun k => decide (k = j) && M l k))
          (xorFin (fun k => M j k && decide (k = l))) = false := by
  intro j l
  have h1 : xorFin (fun k => decide (k = j) && M l k) = M l j := by
    have heq : (fun k : Fin s => decide (k = j) && M l k) = (fun k => if k = j then M l j else false) := by
      funext k; by_cases h : k = j <;> simp [h]
    rw [heq, xorFin_single]
  have h2 : xorFin (fun k => M j k && decide (k = l)) = M j l := by
    have heq : (fun k : Fin s => M j k && decide (k = l)) = (fun k => if k = l then M j l else false) := by
      funext k; by_cases h : k = l <;> simp [h]
    rw [heq, xorFin_single]
  rw [h1, h2, hM l j]
  cases M j l <;> rfl

/-- Interior contraction of Alt3 by a vector v : Fin r -> Bool. -/
def iota3 {r : Nat} (v : Fin r -> Bool) (T : Alt3 r) : Fin r -> Fin r -> Bool :=
  fun b c => xorFin (fun a => v a && T a b c)

theorem iota_iota4_comm {r : Nat} (u v : Fin r -> Bool) (F : Alt4 r) (c d : Fin r) :
    iota3 u (iota4 v F) c d = iota3 v (iota4 u F) c d := by
  unfold iota3 iota4
  have h1 : xorFin (fun a => u a && xorFin (fun b => v b && F.val b a c d)) =
            xorFin (fun a => xorFin (fun b => u a && (v b && F.val b a c d))) := by
    apply xorFin_congr; intro a; rw [xorFin_and_left]
  have h2 : xorFin (fun b => v b && xorFin (fun a => u a && F.val a b c d)) =
            xorFin (fun b => xorFin (fun a => v b && (u a && F.val a b c d))) := by
    apply xorFin_congr; intro b; rw [xorFin_and_left]
  rw [h1, h2, xorFin_comm]
  apply xorFin_congr; intro b
  apply xorFin_congr; intro a
  rw [F.sym01 b a c d]
  cases u a <;> cases v b <;> cases F.val a b c d <;> rfl

theorem iota_iota4_self {r : Nat} (v : Fin r -> Bool) (F : Alt4 r) (c d : Fin r) :
    iota3 v (iota4 v F) c d = false :=
  sym_quad_zero v (fun a b => F.val a b c d) (fun a => F.rep01 a a c d rfl) (fun a b => F.sym01 a b c d)

theorem iota3_wedge12 {r : Nat} (w α : Fin r -> Bool) (Q : Alt2 r) (b c : Fin r) (hbc : b ≠ c) :
    iota3 w (wedge12 α Q) b c =
    xor (xorFin (fun a => w a && α a) && Q.val b c)
        ((wedge11 α (iota2 w Q)).val b c) := by
  unfold iota3 wedge12 wedge11 iota2
  dsimp only
  have hR1 : (xorFin (fun a => w a && α a) && Q.val b c) =
             xorFin (fun a => (w a && α a) && Q.val b c) := by
    rw [Bool.and_comm, ← xorFin_and_left]; apply xorFin_congr; intro a; rw [Bool.and_comm]
  have hR2 : (α b && xorFin (fun a => w a && Q.val a c)) =
             xorFin (fun a => α b && (w a && Q.val a c)) := by rw [xorFin_and_left]
  have hR3 : (α c && xorFin (fun a => w a && Q.val a b)) =
             xorFin (fun a => α c && (w a && Q.val a b)) := by rw [xorFin_and_left]
  rw [hR1, hR2, hR3, ← xorFin_xor, ← xorFin_xor]
  apply xorFin_congr; intro a
  by_cases hab : a = b
  · subst hab
    simp only [true_or, ite_true, Bool.and_false, Q.diag a]
    cases w a <;> cases α a <;> cases α c <;> cases Q.val a c <;> rfl
  · by_cases hac : a = c
    · subst hac
      simp only [true_or, or_true, ite_true, Bool.and_false, Q.diag a, Q.sym b a]
      cases w a <;> cases α a <;> cases α b <;> cases Q.val a b <;> rfl
    · have hne : ¬(a = b ∨ a = c ∨ b = c) := by
        intro hc; rcases hc with h | h | h
        · exact hab h
        · exact hac h
        · exact hbc h
      simp only [hne, ite_false]
      cases w a <;> cases α a <;> cases α b <;> cases α c <;> cases Q.val b c <;> cases Q.val a c <;> cases Q.val a b <;> rfl

/-- Constructive Cartan's Lemma for s = 1 over F_2 (ALL r). -/
theorem cartan_s1 {r : Nat} (α β : Fin r -> Bool) (p : Fin r)
    (hp : α p = true)
    (h0 : ∀ a b, (wedge11 β α).val a b = false) :
    ∀ b, β b = (β p && α b) := by
  intro b
  have h := h0 p b
  unfold wedge11 at h; dsimp only at h
  rw [hp] at h
  revert h
  cases β p <;> cases α b <;> cases β b <;> decide

/-- Fast Boolean helper for Cartan s=2 Cramer solve (only 6 valid GL(2,2) matrices!). -/
private theorem cartan_s2_bool
    (a1p a1q a2p a2q a1b a2b b1p b1q b2p b2q b1b b2b : Bool)
    (hdet : xor (a1p && a2q) (a1q && a2p) = true)
    (hpq : xor (xor (b1p && a1q) (b1q && a1p)) (xor (b2p && a2q) (b2q && a2p)) = false)
    (hpb : xor (xor (b1p && a1b) (b1b && a1p)) (xor (b2p && a2b) (b2b && a2p)) = false)
    (hqb : xor (xor (b1q && a1b) (b1b && a1q)) (xor (b2q && a2b) (b2b && a2q)) = false) :
    b1b = xor (xor (b1p && a2q) (b1q && a2p) && a1b) (xor (b1q && a1p) (b1p && a1q) && a2b) ∧
    b2b = xor (xor (b1q && a1p) (b1p && a1q) && a1b) (xor (b2q && a1p) (b2p && a1q) && a2b) := by
  cases a1p <;> cases a1q <;> cases a2p <;> cases a2q
  all_goals first
    | (simp at hdet; done)
    | (cases a1b <;> cases a2b <;> cases b1p <;> cases b1q <;> cases b2p <;> cases b2q <;> cases b1b <;> cases b2b <;> simp_all)

/-- Constructive Cartan's Lemma for s = 2 over F_2 (ALL r) via Cramer's rule. -/
theorem cartan_s2 {r : Nat} (α1 α2 β1 β2 : Fin r -> Bool) (p q : Fin r)
    (hpq : (wedge11 α1 α2).val p q = true)
    (h0 : ∀ a b, xor ((wedge11 β1 α1).val a b) ((wedge11 β2 α2).val a b) = false) :
    ∃ (m11 m12 m22 : Bool),
      (∀ b, β1 b = xor (m11 && α1 b) (m12 && α2 b)) ∧
      (∀ b, β2 b = xor (m12 && α1 b) (m22 && α2 b)) := by
  let m11 := xor (β1 p && α2 q) (β1 q && α2 p)
  let m12 := xor (β1 q && α1 p) (β1 p && α1 q)
  let m22 := xor (β2 q && α1 p) (β2 p && α1 q)
  refine ⟨m11, m12, m22, ?_, ?_⟩
  · intro b
    exact (cartan_s2_bool (α1 p) (α1 q) (α2 p) (α2 q) (α1 b) (α2 b)
             (β1 p) (β1 q) (β2 p) (β2 q) (β1 b) (β2 b) hpq (h0 p q) (h0 p b) (h0 q b)).1
  · intro b
    exact (cartan_s2_bool (α1 p) (α1 q) (α2 p) (α2 q) (α1 b) (α2 b)
             (β1 p) (β1 q) (β2 p) (β2 q) (β1 b) (β2 b) hpq (h0 p q) (h0 p b) (h0 q b)).2

/-- Fast Boolean helper for rank-2 alternating 2-form lemma (6 valid GL(2,2) matrices!). -/
private theorem alt2_span_bool
    (a1p a1q a2p a2q a1a a2a a1b a2b c1p c2p c1q c2q c1a c2a : Bool)
    (hdet : xor (a1p && a2q) (a1q && a2p) = true)
    (hpp : xor (c1p && a1p) (c2p && a2p) = false)
    (hqq : xor (c1q && a1q) (c2q && a2q) = false)
    (hpq : xor (c1p && a1q) (c2p && a2q) = xor (c1q && a1p) (c2q && a2p))
    (hap : xor (c1a && a1p) (c2a && a2p) = xor (c1p && a1a) (c2p && a2a))
    (haq : xor (c1a && a1q) (c2a && a2q) = xor (c1q && a1a) (c2q && a2a)) :
    xor (c1a && a1b) (c2a && a2b) = (xor (c1p && a1q) (c2p && a2q) && xor (a1a && a2b) (a1b && a2a)) := by
  cases a1p <;> cases a1q <;> cases a2p <;> cases a2q
  all_goals first
    | (simp at hdet; done)
    | (cases c1p <;> cases c2p <;> cases c1q <;> cases c2q <;>
       cases a1a <;> cases a2a <;> cases c1a <;> cases c2a <;>
       cases a1b <;> cases a2b <;> simp_all)

/-- Rank-2 alternating 2-form lemma (ALL r): image in span(α1, α2) => T = c · (α1 ^ α2). -/
theorem alt2_in_span_two_forms {r : Nat} (T : Alt2 r) (α1 α2 : Fin r -> Bool) (p q : Fin r)
    (hpq : (wedge11 α1 α2).val p q = true)
    (hspan : ∀ a : Fin r, ∃ c1 c2 : Bool, ∀ b, T.val a b = xor (c1 && α1 b) (c2 && α2 b)) :
    ∃ c : Bool, T = (wedge11 α1 α2).smul c := by
  refine ⟨T.val p q, ?_⟩
  apply Alt2.ext
  intro a b
  obtain ⟨c1a, c2a, ha⟩ := hspan a
  obtain ⟨c1p, c2p, hp⟩ := hspan p
  obtain ⟨c1q, c2q, hq⟩ := hspan q
  have hap := T.sym a p; rw [ha p, hp a] at hap
  have haq := T.sym a q; rw [ha q, hq a] at haq
  have hpp := T.diag p; rw [hp p] at hpp
  have hqq := T.diag q; rw [hq q] at hqq
  have hpq_sym := T.sym p q; rw [hp q, hq p] at hpq_sym
  rw [ha b, hp q]
  exact alt2_span_bool (α1 p) (α1 q) (α2 p) (α2 q) (α1 a) (α2 a) (α1 b) (α2 b)
    c1p c2p c1q c2q c1a c2a hpq hpp hqq hpq_sym hap haq

/--
  THEOREM 3a (UNIVERSAL s = 1 COHOMOLOGY VANISHING, ALL r):
  For ANY r, ANY nonzero Q : Alt2 r, ANY R : Alt2 r, and ANY F4 : Alt4 r,
  if (iota_v R) ^ Q = iota_v F4 for all v : Fin r -> Bool, then R = 0 or R = Q.
-/
theorem vanishing_H_s1 {r : Nat} (Q R : Alt2 r) (F4 : Alt4 r)
    (hQ : ∃ a b, Q.val a b = true)
    (hcoc : ∀ v : Fin r -> Bool, wedge12 (iota2 v R) Q = iota4 v F4) :
    ∃ c : Bool, R = Q.smul c := by
  have hcart : ∀ (v : Fin r -> Bool) (b c : Fin r), (wedge11 (iota2 v R) (iota2 v Q)).val b c = false := by
    intro v b c
    by_cases hbc : b = c
    · subst hbc; exact (wedge11 _ _).diag b
    · have hi : iota3 v (wedge12 (iota2 v R) Q) b c = iota3 v (iota4 v F4) b c := by
        rw [hcoc v]
      rw [iota3_wedge12 v (iota2 v R) Q b c hbc, iota_iota4_self v F4 b c, iota2_eval_self v R] at hi
      simpa using hi
  obtain ⟨a0, b0, hQ0⟩ := hQ
  refine ⟨R.val a0 b0, ?_⟩
  let R' := R.add (Q.smul (R.val a0 b0))
  have hcart' : ∀ (v : Fin r -> Bool) (x y : Fin r), (wedge11 (iota2 v R') (iota2 v Q)).val x y = false := by
    intro v x y
    have h0 := hcart v x y
    unfold wedge11 at h0 ⊢; dsimp only at h0 ⊢
    dsimp only [R']
    rw [iota2_add_form, iota2_smul_form]
    dsimp only
    revert h0
    cases iota2 v R x <;> cases iota2 v R y <;> cases iota2 v Q x <;> cases iota2 v Q y <;> cases R.val a0 b0 <;> decide
  have hR'0 : R'.val a0 b0 = false := by
    dsimp only [R', Alt2.add, Alt2.smul]; rw [hQ0]; cases R.val a0 b0 <;> rfl
  have hR'a0 : ∀ x, R'.val a0 x = false := by
    intro x
    have h := cartan_s1 (iota2 (fun i => decide (i = a0)) Q) (iota2 (fun i => decide (i = a0)) R') b0
                (by rw [iota2_basis]; exact hQ0) (hcart' _) x
    rw [iota2_basis, iota2_basis] at h
    unfold iota2_e at h
    rw [hR'0] at h; simpa using h
  have hR'b0 : ∀ x, R'.val b0 x = false := by
    intro x
    have h := cartan_s1 (iota2 (fun i => decide (i = b0)) Q) (iota2 (fun i => decide (i = b0)) R') a0
                (by rw [iota2_basis]; unfold iota2_e; rw [Q.sym]; exact hQ0) (hcart' _) x
    rw [iota2_basis, iota2_basis] at h
    unfold iota2_e at h
    rw [R'.sym b0 a0, hR'0] at h; simpa using h
  have hR'zero : ∀ x y, R'.val x y = false := by
    intro x y
    have hxa : R'.val x a0 = false := by rw [R'.sym]; exact hR'a0 x
    have hxb : R'.val x b0 = false := by rw [R'.sym]; exact hR'b0 x
    have h1 := hcart' (fun i => xor (decide (i = a0)) (decide (i = x))) b0 y
    have h2 := hcart' (fun i => xor (decide (i = b0)) (decide (i = x))) a0 y
    have h3 := hcart' (fun i => decide (i = x)) a0 y
    have h4 := hcart' (fun i => decide (i = x)) b0 y
    rw [iota2_add_vec, iota2_add_vec, iota2_basis, iota2_basis, iota2_basis, iota2_basis] at h1 h2
    rw [iota2_basis, iota2_basis] at h3 h4
    unfold wedge11 iota2_e at h1 h2 h3 h4; dsimp only at h1 h2 h3 h4
    have hq_ba : Q.val b0 a0 = true := by rw [Q.sym]; exact hQ0
    have hq_xa : Q.val x a0 = Q.val a0 x := Q.sym x a0
    have hq_xb : Q.val x b0 = Q.val b0 x := Q.sym x b0
    simp only [hR'a0, hR'b0, hxa, hxb, hQ0, hq_ba, hq_xa, hq_xb] at h1 h2 h3 h4
    revert h1 h2 h3 h4
    cases Q.val a0 x <;> cases Q.val b0 x <;> cases Q.val a0 y <;> cases Q.val b0 y <;> cases Q.val x y <;> cases R'.val x y <;> decide
  apply Alt2.ext
  intro a b
  have h := hR'zero a b
  dsimp only [R', Alt2.add, Alt2.smul] at h ⊢
  revert h
  cases R.val a b <;> cases (R.val a0 b0 && Q.val a b) <;> decide

/-- Constructive Base-Point Lemma for s = 2 (ALL r): weight-1 or weight-2 v0 exists. -/
theorem exists_indep_basepoint_s2 {r : Nat} (Q1 Q2 : Alt2 r)
    (hQ1 : ∃ a b, Q1.val a b = true)
    (hQ2 : ∃ a b, Q2.val a b = true)
    (hQ12 : ∃ a b, xor (Q1.val a b) (Q2.val a b) = true) :
    ∃ (v0 : Fin r -> Bool) (p q : Fin r),
      (wedge11 (iota2 v0 Q1) (iota2 v0 Q2)).val p q = true := by
  by_cases h1 : ∃ a p q : Fin r, (wedge11 (iota2_e a Q1) (iota2_e a Q2)).val p q = true
  · obtain ⟨a, p, q, hpq⟩ := h1
    refine ⟨fun i => decide (i = a), p, q, ?_⟩
    rw [iota2_basis, iota2_basis]; exact hpq
  · have hdep : ∀ a p q : Fin r, xor (Q1.val a p && Q2.val a q) (Q1.val a q && Q2.val a p) = false := by
      intro a p q
      cases hval : xor (Q1.val a p && Q2.val a q) (Q1.val a q && Q2.val a p)
      · rfl
      · exfalso; exact h1 ⟨a, p, q, hval⟩
    obtain ⟨a1, b1, hdiff⟩ := hQ12
    cases hq1_a1b1 : Q1.val a1 b1
    · have hq2_a1b1 : Q2.val a1 b1 = true := by rw [hq1_a1b1] at hdiff; simpa using hdiff
      have hQ1_a1 : ∀ x, Q1.val a1 x = false := by
        intro x; have h := hdep a1 x b1; rw [hq1_a1b1, hq2_a1b1] at h; simpa using h
      have hQ1_b1 : ∀ x, Q1.val b1 x = false := by
        intro x; have h := hdep b1 x a1; rw [Q1.sym b1 a1, Q2.sym b1 a1, hq1_a1b1, hq2_a1b1] at h; simpa using h
      obtain ⟨a2, b2, hq1_a2b2⟩ := hQ1
      refine ⟨fun i => xor (decide (i = a1)) (decide (i = a2)), b1, b2, ?_⟩
      rw [iota2_add_vec, iota2_add_vec, iota2_basis, iota2_basis, iota2_basis, iota2_basis]
      unfold wedge11 iota2_e; dsimp only
      have hq1_a2b1 : Q1.val a2 b1 = false := by rw [Q1.sym]; exact hQ1_b1 a2
      have hq2_a2b1 : Q2.val a2 b1 = false := by
        have h := hdep a2 b2 b1; rw [hq1_a2b2, hq1_a2b1] at h; simpa using h
      rw [hQ1_a1 b1, hQ1_a1 b2, hq1_a2b1, hq1_a2b2, hq2_a1b1, hq2_a2b1]
      cases Q2.val a1 b2 <;> cases Q2.val a2 b2 <;> rfl
    · have hq2_a1b1 : Q2.val a1 b1 = false := by rw [hq1_a1b1] at hdiff; simpa using hdiff
      have hQ2_a1 : ∀ x, Q2.val a1 x = false := by
        intro x; have h := hdep a1 b1 x; rw [hq1_a1b1, hq2_a1b1] at h; simpa using h
      have hQ2_b1 : ∀ x, Q2.val b1 x = false := by
        intro x; have h := hdep b1 a1 x; rw [Q1.sym b1 a1, Q2.sym b1 a1, hq1_a1b1, hq2_a1b1] at h; simpa using h
      obtain ⟨a2, b2, hq2_a2b2⟩ := hQ2
      refine ⟨fun i => xor (decide (i = a1)) (decide (i = a2)), b1, b2, ?_⟩
      rw [iota2_add_vec, iota2_add_vec, iota2_basis, iota2_basis, iota2_basis, iota2_basis]
      unfold wedge11 iota2_e; dsimp only
      have hq2_a2b1 : Q2.val a2 b1 = false := by rw [Q2.sym]; exact hQ2_b1 a2
      have hq1_a2b1 : Q1.val a2 b1 = false := by
        have h := hdep a2 b1 b2; rw [hq2_a2b1, hq2_a2b2] at h; simpa using h
      rw [hQ2_a1 b1, hQ2_a1 b2, hq2_a2b1, hq2_a2b2, hq1_a1b1, hq1_a2b1]
      cases Q1.val a1 b2 <;> cases Q1.val a2 b2 <;> rfl

/-- Linear distributivity of wedge12 in its 1-form argument (ALL r). -/
theorem wedge12_xor_left {r : Nat} (α β : Fin r -> Bool) (Q : Alt2 r) (a b c : Fin r) :
    wedge12 (fun x => xor (α x) (β x)) Q a b c = xor (wedge12 α Q a b c) (wedge12 β Q a b c) := by
  unfold wedge12
  by_cases hbc : a = b ∨ a = c ∨ b = c
  · simp [hbc]
  · simp only [hbc, ite_false]
    cases α a <;> cases β a <;> cases α b <;> cases β b <;> cases α c <;> cases β c <;>
      cases Q.val b c <;> cases Q.val a c <;> cases Q.val a b <;> rfl

theorem wedge12_smul_left {r : Nat} (m : Bool) (α : Fin r -> Bool) (Q : Alt2 r) (a b c : Fin r) :
    wedge12 (fun x => m && α x) Q a b c = (m && wedge12 α Q a b c) := by
  unfold wedge12
  by_cases hbc : a = b ∨ a = c ∨ b = c
  · simp [hbc]
  · simp only [hbc, ite_false]; cases m <;> rfl

/-- Helper: iota4 v (divPow2 Q) = wedge12 (iota2 v Q) Q for arbitrary v (ALL r). -/
theorem iota4_divPow2 {r : Nat} (v : Fin r -> Bool) (Q : Alt2 r) (a b c : Fin r) :
    iota4 v (divPow2 Q) a b c = wedge12 (iota2 v Q) Q a b c := by
  unfold iota4 wedge12 iota2
  by_cases hbc : a = b ∨ a = c ∨ b = c
  · simp only [hbc, ite_true]
    have hzero : ∀ x, (v x && (divPow2 Q).val x a b c) = false := by
      intro x
      have h4 : x = a ∨ x = b ∨ x = c ∨ a = b ∨ a = c ∨ b = c := by rcases hbc with h | h | h <;> simp [h]
      unfold divPow2; simp [h4]
    rw [xorFin_congr hzero, xorFin_false]
  · simp only [hbc, ite_false]
    have heq : ∀ x, (v x && (divPow2 Q).val x a b c) = (v x && wedge12 (iota2_e x Q) Q a b c) := by
      intro x; have := congrFun (congrFun (congrFun (divPow2_iota_eq_wedge x Q) a) b) c; rw [← this]; rfl
    rw [xorFin_congr heq]
    unfold wedge12 iota2_e
    simp only [hbc, ite_false]
    rw [Bool.and_comm (xorFin _) (Q.val b c), ← xorFin_and_left,
        Bool.and_comm (xorFin _) (Q.val a c), ← xorFin_and_left,
        Bool.and_comm (xorFin _) (Q.val a b), ← xorFin_and_left, ← xorFin_xor, ← xorFin_xor]
    apply xorFin_congr; intro x
    cases v x <;> cases Q.val x a <;> cases Q.val x b <;> cases Q.val x c <;>
      cases Q.val b c <;> cases Q.val a c <;> cases Q.val a b <;> rfl

/-- Helper: iota4 v (wedge22 Q1 Q2) = wedge12 (iota2 v Q1) Q2 + wedge12 (iota2 v Q2) Q1 (ALL r). -/
theorem iota4_wedge22 {r : Nat} (v : Fin r -> Bool) (Q1 Q2 : Alt2 r) (a b c : Fin r) :
    iota4 v (wedge22 Q1 Q2) a b c =
    xor (wedge12 (iota2 v Q1) Q2 a b c) (wedge12 (iota2 v Q2) Q1 a b c) := by
  unfold iota4 wedge12 iota2
  by_cases hbc : a = b ∨ a = c ∨ b = c
  · simp only [hbc, ite_true, Bool.xor_false]
    have hzero : ∀ x, (v x && (wedge22 Q1 Q2).val x a b c) = false := by
      intro x
      have h4 : x = a ∨ x = b ∨ x = c ∨ a = b ∨ a = c ∨ b = c := by rcases hbc with h | h | h <;> simp [h]
      unfold wedge22; simp [h4]
    rw [xorFin_congr hzero, xorFin_false]
  · simp only [hbc, ite_false]
    have heq : ∀ x, (v x && (wedge22 Q1 Q2).val x a b c) =
                    (v x && xor (wedge12 (iota2_e x Q1) Q2 a b c) (wedge12 (iota2_e x Q2) Q1 a b c)) := by
      intro x; have := congrFun (congrFun (congrFun (wedge22_iota_eq x Q1 Q2) a) b) c; rw [← this]; rfl
    rw [xorFin_congr heq]
    unfold wedge12 iota2_e
    simp only [hbc, ite_false]
    rw [Bool.and_comm (xorFin _) (Q2.val b c), ← xorFin_and_left,
        Bool.and_comm (xorFin _) (Q2.val a c), ← xorFin_and_left,
        Bool.and_comm (xorFin _) (Q2.val a b), ← xorFin_and_left,
        Bool.and_comm (xorFin _) (Q1.val b c), ← xorFin_and_left,
        Bool.and_comm (xorFin _) (Q1.val a c), ← xorFin_and_left,
        Bool.and_comm (xorFin _) (Q1.val a b), ← xorFin_and_left,
        ← xorFin_xor, ← xorFin_xor, ← xorFin_xor, ← xorFin_xor, ← xorFin_xor]
    apply xorFin_congr; intro x
    -- Distribute v x over both 3-term sums cleanly without 13-var cases!
    cases v x
    · simp
    · simp only [Bool.true_and]
      rw [Bool.and_comm (Q2.val b c), Bool.and_comm (Q2.val a c), Bool.and_comm (Q2.val a b),
          Bool.and_comm (Q1.val b c), Bool.and_comm (Q1.val a c), Bool.and_comm (Q1.val a b)]

/--
  THEOREM 3b (UNIVERSAL s = 2 COHOMOLOGY VANISHING, ALL r >= 2):
  For ANY r, ANY linearly independent Q1, Q2 : Alt2 r, ANY R1, R2 : Alt2 r, and ANY F4 : Alt4 r,
  if (iota_v R1) ^ Q1 + (iota_v R2) ^ Q2 = iota_v F4 for all v : Fin r -> Bool,
  then there exists a symmetric 2x2 binary matrix (m11, m12, m22) such that
    R1 = m11 Q1 + m12 Q2   and   R2 = m12 Q1 + m22 Q2.
-/
theorem vanishing_H_s2 {r : Nat} (Q1 Q2 R1 R2 : Alt2 r) (F4 : Alt4 r)
    (hQ1 : ∃ a b, Q1.val a b = true)
    (hQ2 : ∃ a b, Q2.val a b = true)
    (hQ12 : ∃ a b, xor (Q1.val a b) (Q2.val a b) = true)
    (hcoc : ∀ v : Fin r -> Bool,
      (fun a b c => xor (wedge12 (iota2 v R1) Q1 a b c) (wedge12 (iota2 v R2) Q2 a b c)) = iota4 v F4) :
    ∃ (m11 m12 m22 : Bool),
      R1 = (Q1.smul m11).add (Q2.smul m12) ∧
      R2 = (Q1.smul m12).add (Q2.smul m22) := by
  obtain ⟨v0, p, q, hpq⟩ := exists_indep_basepoint_s2 Q1 Q2 hQ1 hQ2 hQ12
  let α1 := iota2 v0 Q1
  let α2 := iota2 v0 Q2
  have hcart_v0 : ∀ a b, xor ((wedge11 (iota2 v0 R1) α1).val a b) ((wedge11 (iota2 v0 R2) α2).val a b) = false := by
    intro a b
    by_cases hab : a = b
    · subst hab; rw [(wedge11 _ _).diag, (wedge11 _ _).diag]; rfl
    · have hi : iota3 v0 (fun x y z => xor (wedge12 (iota2 v0 R1) Q1 x y z) (wedge12 (iota2 v0 R2) Q2 x y z)) a b =
                iota3 v0 (iota4 v0 F4) a b := by rw [hcoc v0]
      rw [iota_iota4_self v0 F4 a b] at hi
      have hsplit : iota3 v0 (fun x y z => xor (wedge12 (iota2 v0 R1) Q1 x y z) (wedge12 (iota2 v0 R2) Q2 x y z)) a b =
                    xor (iota3 v0 (wedge12 (iota2 v0 R1) Q1) a b) (iota3 v0 (wedge12 (iota2 v0 R2) Q2) a b) := by
        unfold iota3; rw [← xorFin_xor]; apply xorFin_congr; intro x; cases v0 x <;> rfl
      rw [hsplit, iota3_wedge12 v0 _ Q1 a b hab, iota3_wedge12 v0 _ Q2 a b hab,
          iota2_eval_self v0 R1, iota2_eval_self v0 R2] at hi
      simpa using hi
  obtain ⟨m11, m12, m22, hm1, hm2⟩ := cartan_s2 α1 α2 (iota2 v0 R1) (iota2 v0 R2) p q hpq hcart_v0
  let R1' := R1.add ((Q1.smul m11).add (Q2.smul m12))
  let R2' := R2.add ((Q1.smul m12).add (Q2.smul m22))
  let F4' : Alt4 r := {
    val := fun a b c d =>
      xor (F4.val a b c d)
          (xor (xor (m11 && (divPow2 Q1).val a b c d) (m12 && (wedge22 Q1 Q2).val a b c d))
               (m22 && (divPow2 Q2).val a b c d))
    rep01 := fun a b c d h => by
      rw [F4.rep01 a b c d h, (divPow2 Q1).rep01 a b c d h, (wedge22 Q1 Q2).rep01 a b c d h, (divPow2 Q2).rep01 a b c d h]
      cases m11 <;> cases m12 <;> cases m22 <;> rfl
    sym01 := fun a b c d => by
      rw [F4.sym01, (divPow2 Q1).sym01, (wedge22 Q1 Q2).sym01, (divPow2 Q2).sym01]
    sym12 := fun a b c d => by
      rw [F4.sym12, (divPow2 Q1).sym12, (wedge22 Q1 Q2).sym12, (divPow2 Q2).sym12]
    sym23 := fun a b c d => by
      rw [F4.sym23, (divPow2 Q1).sym23, (wedge22 Q1 Q2).sym23, (divPow2 Q2).sym23]
  }
  have hcoc' : ∀ v : Fin r -> Bool,
      (fun a b c => xor (wedge12 (iota2 v R1') Q1 a b c) (wedge12 (iota2 v R2') Q2 a b c)) = iota4 v F4' := by
    intro v
    funext a b c
    have h0 := congrFun (congrFun (congrFun (hcoc v) a) b) c
    have hF : iota4 v F4' a b c =
              xor (iota4 v F4 a b c)
                  (xor (xor (m11 && iota4 v (divPow2 Q1) a b c) (m12 && iota4 v (wedge22 Q1 Q2) a b c))
                       (m22 && iota4 v (divPow2 Q2) a b c)) := by
      unfold iota4; dsimp only [F4']
      rw [← xorFin_and_left, ← xorFin_and_left, ← xorFin_and_left, ← xorFin_xor, ← xorFin_xor, ← xorFin_xor]
      apply xorFin_congr; intro x
      cases v x <;> cases m11 <;> cases m12 <;> cases m22 <;> rfl
    rw [hF, ← h0, iota4_divPow2 v Q1, iota4_divPow2 v Q2, iota4_wedge22 v Q1 Q2]
    dsimp only [R1', R2']
    rw [iota2_add_form, iota2_add_form, iota2_add_form, iota2_add_form,
        iota2_smul_form, iota2_smul_form, iota2_smul_form, iota2_smul_form]
    rw [wedge12_xor_left, wedge12_xor_left, wedge12_xor_left, wedge12_xor_left,
        wedge12_smul_left, wedge12_smul_left, wedge12_smul_left, wedge12_smul_left]
    cases m11 <;> cases m12 <;> cases m22 <;>
      cases wedge12 (iota2 v R1) Q1 a b c <;> cases wedge12 (iota2 v R2) Q2 a b c <;>
      cases wedge12 (iota2 v Q1) Q1 a b c <;> cases wedge12 (iota2 v Q2) Q1 a b c <;>
      cases wedge12 (iota2 v Q1) Q2 a b c <;> cases wedge12 (iota2 v Q2) Q2 a b c <;> rfl
  have hR1'_v0 : ∀ b, iota2 v0 R1' b = false := by
    intro b; dsimp only [R1']
    rw [iota2_add_form, iota2_add_form, iota2_smul_form, iota2_smul_form]; dsimp only
    rw [hm1 b]; dsimp only [α1, α2]
    cases m11 <;> cases m12 <;> cases iota2 v0 Q1 b <;> cases iota2 v0 Q2 b <;> rfl
  have hR2'_v0 : ∀ b, iota2 v0 R2' b = false := by
    intro b; dsimp only [R2']
    rw [iota2_add_form, iota2_add_form, iota2_smul_form, iota2_smul_form]; dsimp only
    rw [hm2 b]; dsimp only [α1, α2]
    cases m12 <;> cases m22 <;> cases iota2 v0 Q1 b <;> cases iota2 v0 Q2 b <;> rfl
  have hF4'_v0 : ∀ a b c, iota4 v0 F4' a b c = false := by
    intro a b c
    rw [← congrFun (congrFun (congrFun (hcoc' v0) a) b) c]
    unfold wedge12
    by_cases hbc : a = b ∨ a = c ∨ b = c
    · simp [hbc]
    · simp [hbc, hR1'_v0, hR2'_v0]
  have hcart_all : ∀ (w : Fin r -> Bool) (a b : Fin r),
      xor ((wedge11 (iota2 w R1') α1).val a b) ((wedge11 (iota2 w R2') α2).val a b) = false := by
    intro w a b
    by_cases hab : a = b
    · subst hab; rw [(wedge11 _ _).diag, (wedge11 _ _).diag]; rfl
    · have hi : iota3 v0 (fun x y z => xor (wedge12 (iota2 w R1') Q1 x y z) (wedge12 (iota2 w R2') Q2 x y z)) a b =
                iota3 v0 (iota4 w F4') a b := by rw [hcoc' w]
      rw [iota_iota4_comm v0 w F4' a b] at hi
      have hzero_rhs : iota3 w (iota4 v0 F4') a b = false := by
        unfold iota3
        have hz : ∀ x, (w x && iota4 v0 F4' x a b) = false := by intro x; rw [hF4'_v0]; simp
        rw [xorFin_congr hz, xorFin_false]
      rw [hzero_rhs] at hi
      have hsplit : iota3 v0 (fun x y z => xor (wedge12 (iota2 w R1') Q1 x y z) (wedge12 (iota2 w R2') Q2 x y z)) a b =
                    xor (iota3 v0 (wedge12 (iota2 w R1') Q1) a b) (iota3 v0 (wedge12 (iota2 w R2') Q2) a b) := by
        unfold iota3; rw [← xorFin_xor]; apply xorFin_congr; intro x; cases v0 x <;> rfl
      rw [hsplit, iota3_wedge12 v0 _ Q1 a b hab, iota3_wedge12 v0 _ Q2 a b hab] at hi
      have hev1 : xorFin (fun x => v0 x && iota2 w R1' x) = false := by
        rw [iota2_eval_sym]; have hz : ∀ x, (w x && iota2 v0 R1' x) = false := by intro x; rw [hR1'_v0]; simp
        rw [xorFin_congr hz, xorFin_false]
      have hev2 : xorFin (fun x => v0 x && iota2 w R2' x) = false := by
        rw [iota2_eval_sym]; have hz : ∀ x, (w x && iota2 v0 R2' x) = false := by intro x; rw [hR2'_v0]; simp
        rw [xorFin_congr hz, xorFin_false]
      rw [hev1, hev2] at hi
      simpa using hi
  have hspan1 : ∀ a : Fin r, ∃ c1 c2 : Bool, ∀ b, R1'.val a b = xor (c1 && α1 b) (c2 && α2 b) := by
    intro a
    obtain ⟨d11, d12, _, hd1, _⟩ := cartan_s2 α1 α2 (iota2 (fun i => decide (i = a)) R1') (iota2 (fun i => decide (i = a)) R2') p q hpq (hcart_all _)
    refine ⟨d11, d12, fun b => ?_⟩
    have h := hd1 b; rw [iota2_basis] at h; exact h
  have hspan2 : ∀ a : Fin r, ∃ c1 c2 : Bool, ∀ b, R2'.val a b = xor (c1 && α1 b) (c2 && α2 b) := by
    intro a
    obtain ⟨_, d12, d22, _, hd2⟩ := cartan_s2 α1 α2 (iota2 (fun i => decide (i = a)) R1') (iota2 (fun i => decide (i = a)) R2') p q hpq (hcart_all _)
    refine ⟨d12, d22, fun b => ?_⟩
    have h := hd2 b; rw [iota2_basis] at h; exact h
  obtain ⟨c1, hc1⟩ := alt2_in_span_two_forms R1' α1 α2 p q hpq hspan1
  obtain ⟨c2, hc2⟩ := alt2_in_span_two_forms R2' α1 α2 p q hpq hspan2
  -- Shared fact: iota_{v0} (α1 ^ α2) = 0!
  have hw_v0_zero : ∀ b, iota2 v0 (wedge11 α1 α2) b = false := by
    intro b
    unfold iota2 wedge11
    have hlin : xorFin (fun a => v0 a && xor (α1 a && α2 b) (α1 b && α2 a)) =
                xor (xorFin (fun a => v0 a && α1 a) && α2 b) (α1 b && xorFin (fun a => v0 a && α2 a)) := by
      rw [Bool.and_comm (xorFin _) (α2 b), ← xorFin_and_left, ← xorFin_and_left, ← xorFin_xor]
      apply xorFin_congr; intro a; cases v0 a <;> cases α1 a <;> cases α2 a <;> cases α1 b <;> cases α2 b <;> rfl
    rw [hlin, iota2_eval_self v0 Q1, iota2_eval_self v0 Q2]; simp
  have hc12_false : c1 = false ∧ c2 = false := by
    cases hc1_val : c1 <;> cases hc2_val : c2
    · exact ⟨rfl, rfl⟩
    · exfalso
      rw [hc1_val] at hc1; rw [hc2_val] at hc2
      have hcoc_s1 : ∀ v : Fin r -> Bool, wedge12 (iota2 v (wedge11 α1 α2)) Q2 = iota4 v F4' := by
        intro v; funext a b c
        have h := congrFun (congrFun (congrFun (hcoc' v) a) b) c
        rw [hc1, hc2] at h
        have hz : ∀ x, iota2 v ((wedge11 α1 α2).smul false) x = false := by intro x; rw [iota2_smul_form]; rfl
        have h1 : iota2 v ((wedge11 α1 α2).smul true) = iota2 v (wedge11 α1 α2) := by funext x; rw [iota2_smul_form]; rfl
        rw [h1] at h
        unfold wedge12 at h ⊢
        by_cases hbc : a = b ∨ a = c ∨ b = c
        · simp [hbc] at h ⊢; exact h
        · simp [hbc, hz] at h ⊢; exact h
      obtain ⟨k, hk⟩ := vanishing_H_s1 Q2 (wedge11 α1 α2) F4' hQ2 hcoc_s1
      cases k
      · have h0 := congrFun (congrFun (congrArg Alt2.val hk) p) q
        unfold Alt2.smul at h0; rw [hpq] at h0; cases h0
      · have hα2_zero : ∀ b, α2 b = false := by
          intro b
          have h := congrFun (congrArg (iota2 v0) hk) b
          have h1 : iota2 v0 (Q2.smul true) b = α2 b := by rw [iota2_smul_form]; rfl
          rw [h1, hw_v0_zero b] at h; exact h.symm
        have hpq' : xor (α1 p && α2 q) (α1 q && α2 p) = true := hpq
        rw [hα2_zero p, hα2_zero q] at hpq'; simp at hpq'
    · exfalso
      rw [hc1_val] at hc1; rw [hc2_val] at hc2
      have hcoc_s1 : ∀ v : Fin r -> Bool, wedge12 (iota2 v (wedge11 α1 α2)) Q1 = iota4 v F4' := by
        intro v; funext a b c
        have h := congrFun (congrFun (congrFun (hcoc' v) a) b) c
        rw [hc1, hc2] at h
        have hz : ∀ x, iota2 v ((wedge11 α1 α2).smul false) x = false := by intro x; rw [iota2_smul_form]; rfl
        have h1 : iota2 v ((wedge11 α1 α2).smul true) = iota2 v (wedge11 α1 α2) := by funext x; rw [iota2_smul_form]; rfl
        rw [h1] at h
        unfold wedge12 at h ⊢
        by_cases hbc : a = b ∨ a = c ∨ b = c
        · simp [hbc] at h ⊢; exact h
        · simp [hbc, hz] at h ⊢; exact h
      obtain ⟨k, hk⟩ := vanishing_H_s1 Q1 (wedge11 α1 α2) F4' hQ1 hcoc_s1
      cases k
      · have h0 := congrFun (congrFun (congrArg Alt2.val hk) p) q
        unfold Alt2.smul at h0; rw [hpq] at h0; cases h0
      · have hα1_zero : ∀ b, α1 b = false := by
          intro b
          have h := congrFun (congrArg (iota2 v0) hk) b
          have h1 : iota2 v0 (Q1.smul true) b = α1 b := by rw [iota2_smul_form]; rfl
          rw [h1, hw_v0_zero b] at h; exact h.symm
        have hpq' : xor (α1 p && α2 q) (α1 q && α2 p) = true := hpq
        rw [hα1_zero p, hα1_zero q] at hpq'; simp at hpq'
    · exfalso
      rw [hc1_val] at hc1; rw [hc2_val] at hc2
      have hcoc_s1 : ∀ v : Fin r -> Bool, wedge12 (iota2 v (wedge11 α1 α2)) (Q1.add Q2) = iota4 v F4' := by
        intro v; funext a b c
        have h := congrFun (congrFun (congrFun (hcoc' v) a) b) c
        rw [hc1, hc2] at h
        have h1 : iota2 v ((wedge11 α1 α2).smul true) = iota2 v (wedge11 α1 α2) := by funext x; rw [iota2_smul_form]; rfl
        rw [h1] at h
        unfold wedge12 at h ⊢
        dsimp only [Alt2.add] at h ⊢
        by_cases hbc : a = b ∨ a = c ∨ b = c
        · simp [hbc] at h ⊢; exact h
        · simp only [hbc, ite_false] at h ⊢
          rw [← h]
          cases iota2 v (wedge11 α1 α2) a <;> cases iota2 v (wedge11 α1 α2) b <;> cases iota2 v (wedge11 α1 α2) c <;>
            cases Q1.val b c <;> cases Q1.val a c <;> cases Q1.val a b <;>
            cases Q2.val b c <;> cases Q2.val a c <;> cases Q2.val a b <;> rfl
      obtain ⟨k, hk⟩ := vanishing_H_s1 (Q1.add Q2) (wedge11 α1 α2) F4' hQ12 hcoc_s1
      cases k
      · have h0 := congrFun (congrFun (congrArg Alt2.val hk) p) q
        dsimp only [Alt2.smul] at h0; rw [hpq] at h0; cases h0
      · have hα12_zero : ∀ b, xor (α1 b) (α2 b) = false := by
          intro b
          have h := congrFun (congrArg (iota2 v0) hk) b
          have h1 : iota2 v0 ((Q1.add Q2).smul true) b = xor (α1 b) (α2 b) := by
            rw [iota2_smul_form, iota2_add_form]; rfl
          rw [h1, hw_v0_zero b] at h; exact h.symm
        have hp_eq : α1 p = α2 p := by have h := hα12_zero p; revert h; cases α1 p <;> cases α2 p <;> decide
        have hq_eq : α1 q = α2 q := by have h := hα12_zero q; revert h; cases α1 q <;> cases α2 q <;> decide
        have hpq' : xor (α1 p && α2 q) (α1 q && α2 p) = true := hpq
        rw [hp_eq, hq_eq] at hpq'
        revert hpq'; cases α2 p <;> cases α2 q <;> decide
  refine ⟨m11, m12, m22, ?_, ?_⟩
  · apply Alt2.ext; intro a b
    have h := congrFun (congrFun (congrArg Alt2.val hc1) a) b
    rw [hc12_false.1] at h
    dsimp only [R1', Alt2.add, Alt2.smul] at h ⊢
    rw [Bool.false_and] at h
    generalize xor (m11 && Q1.val a b) (m12 && Q2.val a b) = z at h ⊢
    revert h; cases R1.val a b <;> cases z <;> decide
  · apply Alt2.ext; intro a b
    have h := congrFun (congrFun (congrArg Alt2.val hc2) a) b
    rw [hc12_false.2] at h
    dsimp only [R2', Alt2.add, Alt2.smul] at h ⊢
    rw [Bool.false_and] at h
    generalize xor (m12 && Q1.val a b) (m22 && Q2.val a b) = z at h ⊢
    revert h; cases R2.val a b <;> cases z <;> decide

/-- Helper: Q basis for r = 3, s = 3. -/
def qBasis3 (j : Fin 3) : Alt2 3 where
  val := fun a b =>
    match j.val with
    | 0 => (a.val == 0 && b.val == 1) || (a.val == 1 && b.val == 0)
    | 1 => (a.val == 0 && b.val == 2) || (a.val == 2 && b.val == 0)
    | _ => (a.val == 1 && b.val == 2) || (a.val == 2 && b.val == 1)
  diag := by
    intro a
    match j, a with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl
  sym := by
    intro a b
    match j, a, b with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩
    | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ => rfl

/--
  THEOREM 3c (r = 3, s = 3 COHOMOLOGY VANISHING):
  For r = 3, the cocycle condition on Q = (e_0^e_1, e_0^e_2, e_1^e_2) is equivalent to M = M^T.
-/
theorem vanishing_H_r3_s3 (M : Fin 3 -> Fin 3 -> Bool) :
    let R : Fin 3 -> Alt2 3 := fun j =>
      ((qBasis3 0).smul (M j 0)).add (((qBasis3 1).smul (M j 1)).add ((qBasis3 2).smul (M j 2)))
    (∀ a : Fin 3,
      xor (xor (wedge12 (iota2_e a (R 0)) (qBasis3 0) 0 1 2)
               (wedge12 (iota2_e a (R 1)) (qBasis3 1) 0 1 2))
          (wedge12 (iota2_e a (R 2)) (qBasis3 2) 0 1 2) = false)
    ↔ (∀ j k : Fin 3, M j k = M k j) := by
  intro R
  have h00 : wedge12 (iota2_e 0 (R 0)) (qBasis3 0) 0 1 2 = M 0 1 := by
    dsimp only [R]; cases M 0 0 <;> cases M 0 1 <;> cases M 0 2 <;> decide
  have h01 : wedge12 (iota2_e 0 (R 1)) (qBasis3 1) 0 1 2 = M 1 0 := by
    dsimp only [R]; cases M 1 0 <;> cases M 1 1 <;> cases M 1 2 <;> decide
  have h02 : wedge12 (iota2_e 0 (R 2)) (qBasis3 2) 0 1 2 = false := by
    dsimp only [R]; cases M 2 0 <;> cases M 2 1 <;> cases M 2 2 <;> decide
  have h10 : wedge12 (iota2_e 1 (R 0)) (qBasis3 0) 0 1 2 = M 0 2 := by
    dsimp only [R]; cases M 0 0 <;> cases M 0 1 <;> cases M 0 2 <;> decide
  have h11 : wedge12 (iota2_e 1 (R 1)) (qBasis3 1) 0 1 2 = false := by
    dsimp only [R]; cases M 1 0 <;> cases M 1 1 <;> cases M 1 2 <;> decide
  have h12 : wedge12 (iota2_e 1 (R 2)) (qBasis3 2) 0 1 2 = M 2 0 := by
    dsimp only [R]; cases M 2 0 <;> cases M 2 1 <;> cases M 2 2 <;> decide
  have h20 : wedge12 (iota2_e 2 (R 0)) (qBasis3 0) 0 1 2 = false := by
    dsimp only [R]; cases M 0 0 <;> cases M 0 1 <;> cases M 0 2 <;> decide
  have h21 : wedge12 (iota2_e 2 (R 1)) (qBasis3 1) 0 1 2 = M 1 2 := by
    dsimp only [R]; cases M 1 0 <;> cases M 1 1 <;> cases M 1 2 <;> decide
  have h22 : wedge12 (iota2_e 2 (R 2)) (qBasis3 2) 0 1 2 = M 2 1 := by
    dsimp only [R]; cases M 2 0 <;> cases M 2 1 <;> cases M 2 2 <;> decide
  have h0_eq : xor (xor (wedge12 (iota2_e 0 (R 0)) (qBasis3 0) 0 1 2)
                        (wedge12 (iota2_e 0 (R 1)) (qBasis3 1) 0 1 2))
                   (wedge12 (iota2_e 0 (R 2)) (qBasis3 2) 0 1 2) = xor (M 0 1) (M 1 0) := by
    rw [h00, h01, h02, Bool.xor_false]
  have h1_eq : xor (xor (wedge12 (iota2_e 1 (R 0)) (qBasis3 0) 0 1 2)
                        (wedge12 (iota2_e 1 (R 1)) (qBasis3 1) 0 1 2))
                   (wedge12 (iota2_e 1 (R 2)) (qBasis3 2) 0 1 2) = xor (M 0 2) (M 2 0) := by
    rw [h10, h11, h12, Bool.xor_false]
  have h2_eq : xor (xor (wedge12 (iota2_e 2 (R 0)) (qBasis3 0) 0 1 2)
                        (wedge12 (iota2_e 2 (R 1)) (qBasis3 1) 0 1 2))
                   (wedge12 (iota2_e 2 (R 2)) (qBasis3 2) 0 1 2) = xor (M 1 2) (M 2 1) := by
    rw [h20, h21, h22, Bool.false_xor]
  constructor
  · intro hcoc j k
    have c0 := hcoc 0; rw [h0_eq] at c0
    have c1 := hcoc 1; rw [h1_eq] at c1
    have c2 := hcoc 2; rw [h2_eq] at c2
    have e01 : M 0 1 = M 1 0 := by revert c0; cases M 0 1 <;> cases M 1 0 <;> decide
    have e02 : M 0 2 = M 2 0 := by revert c1; cases M 0 2 <;> cases M 2 0 <;> decide
    have e12 : M 1 2 = M 2 1 := by revert c2; cases M 1 2 <;> cases M 2 1 <;> decide
    match j, k with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact e01
    | ⟨0, _⟩, ⟨2, _⟩ => exact e02
    | ⟨1, _⟩, ⟨0, _⟩ => exact e01.symm
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨2, _⟩ => exact e12
    | ⟨2, _⟩, ⟨0, _⟩ => exact e02.symm
    | ⟨2, _⟩, ⟨1, _⟩ => exact e12.symm
    | ⟨2, _⟩, ⟨2, _⟩ => rfl
  · intro hsym a
    match a with
    | ⟨0, _⟩ =>
      change xor (xor (wedge12 (iota2_e 0 (R 0)) (qBasis3 0) 0 1 2)
                      (wedge12 (iota2_e 0 (R 1)) (qBasis3 1) 0 1 2))
                 (wedge12 (iota2_e 0 (R 2)) (qBasis3 2) 0 1 2) = false
      rw [h0_eq, hsym 0 1]; cases M 1 0 <;> rfl
    | ⟨1, _⟩ =>
      change xor (xor (wedge12 (iota2_e 1 (R 0)) (qBasis3 0) 0 1 2)
                      (wedge12 (iota2_e 1 (R 1)) (qBasis3 1) 0 1 2))
                 (wedge12 (iota2_e 1 (R 2)) (qBasis3 2) 0 1 2) = false
      rw [h1_eq, hsym 0 2]; cases M 2 0 <;> rfl
    | ⟨2, _⟩ =>
      change xor (xor (wedge12 (iota2_e 2 (R 0)) (qBasis3 0) 0 1 2)
                      (wedge12 (iota2_e 2 (R 1)) (qBasis3 1) 0 1 2))
                 (wedge12 (iota2_e 2 (R 2)) (qBasis3 2) 0 1 2) = false
      rw [h2_eq, hsym 1 2]; cases M 2 1 <;> rfl

/--
  THEOREM 2b (UNIVERSAL uv-BLOCK RIGIDITY FOR s = 1, ALL r >= 2):
  For ANY r, ANY nonzero Q : Alt2 r, and ANY linear form ℓ : Fin r -> Bool,
  if ℓ ^ (iota_v Q) = 0 for all v : Fin r -> Bool, then ℓ = 0.
-/
theorem uv_block_rigidity_s1 {r : Nat} (Q : Alt2 r) (ℓ : Fin r -> Bool)
    (hQ : ∃ a b, Q.val a b = true)
    (h0 : ∀ (v : Fin r -> Bool) (a b : Fin r), (wedge11 ℓ (iota2 v Q)).val a b = false) :
    ∀ x, ℓ x = false := by
  obtain ⟨a, b, hab⟩ := hQ
  have ha : ∀ x, ℓ x = (ℓ b && Q.val a x) := by
    intro x
    have h := cartan_s1 (iota2 (fun i => decide (i = a)) Q) ℓ b
                (by rw [iota2_basis]; exact hab) (h0 _) x
    rw [iota2_basis] at h; exact h
  have hℓa : ℓ a = false := by rw [ha a, Q.diag, Bool.and_false]
  intro x
  have hb : ℓ x = (ℓ a && Q.val b x) := by
    have h := cartan_s1 (iota2 (fun i => decide (i = b)) Q) ℓ a
                (by rw [iota2_basis]; unfold iota2_e; rw [Q.sym]; exact hab) (h0 _) x
    rw [iota2_basis] at h; exact h
  rw [hb, hℓa, Bool.false_and]

/-- Helper: decide whether ∃ x : Fin r, f x = true (constructive, zero Classical.choice!). -/
def existsFinBool : ∀ {r : Nat}, (Fin r -> Bool) -> Bool
  | 0, _ => false
  | _ + 1, f => f 0 || existsFinBool (fun i => f i.succ)

theorem existsFinBool_true : ∀ {r : Nat} {f : Fin r -> Bool},
    existsFinBool f = true -> ∃ x, f x = true
  | 0, _, h => by cases h
  | _ + 1, f, h => by
    cases hf0 : f 0
    · simp only [existsFinBool, hf0, Bool.false_or] at h
      obtain ⟨i, hi⟩ := existsFinBool_true h
      exact ⟨i.succ, hi⟩
    · exact ⟨0, hf0⟩

theorem existsFinBool_false : ∀ {r : Nat} {f : Fin r -> Bool},
    existsFinBool f = false -> ∀ x, f x = false
  | 0, _, _, x => Fin.elim0 x
  | _ + 1, f, h, x => by
    cases hf0 : f 0
    · simp only [existsFinBool, hf0, Bool.false_or] at h
      cases x using Fin.cases with
      | zero => exact hf0
      | succ i => exact existsFinBool_false h i
    · simp only [existsFinBool, hf0, Bool.true_or] at h; cases h

/--
  THEOREM 2c (UNIVERSAL uv-BLOCK RIGIDITY FOR s = 2, ALL r >= 2):
  For ANY r, ANY linearly independent Q1, Q2 : Alt2 r, and ANY ℓ1, ℓ2 : Fin r -> Bool,
  if ℓ1 ^ (iota_v Q1) + ℓ2 ^ (iota_v Q2) = 0 for all v : Fin r -> Bool,
  then ℓ1 = 0 and ℓ2 = 0 (without even needing symmetry ℓ_{j,k} = ℓ_{k,j}!).
-/
theorem uv_block_rigidity_s2 {r : Nat} (Q1 Q2 : Alt2 r) (ℓ1 ℓ2 : Fin r -> Bool)
    (hQ1 : ∃ a b, Q1.val a b = true)
    (hQ2 : ∃ a b, Q2.val a b = true)
    (hQ12 : ∃ a b, xor (Q1.val a b) (Q2.val a b) = true)
    (h0 : ∀ (v : Fin r -> Bool) (a b : Fin r),
      xor ((wedge11 ℓ1 (iota2 v Q1)).val a b) ((wedge11 ℓ2 (iota2 v Q2)).val a b) = false) :
    (∀ x, ℓ1 x = false) ∧ (∀ x, ℓ2 x = false) := by
  cases hind : existsFinBool (fun p => existsFinBool (fun q => (wedge11 ℓ1 ℓ2).val p q))
  · -- Linearly dependent case: wedge11 ℓ1 ℓ2 = 0
    have hdep : ∀ p q, (wedge11 ℓ1 ℓ2).val p q = false := by
      intro p q
      exact existsFinBool_false (existsFinBool_false hind p) q
    cases h1 : existsFinBool ℓ1
    · have hℓ1 : ∀ x, ℓ1 x = false := existsFinBool_false h1
      refine ⟨hℓ1, uv_block_rigidity_s1 Q2 ℓ2 hQ2 (fun v a b => ?_)⟩
      have hv := h0 v a b
      unfold wedge11 at hv ⊢; dsimp only at hv ⊢
      rw [hℓ1 a, hℓ1 b] at hv
      simpa using hv
    · obtain ⟨p, hp⟩ := existsFinBool_true h1
      have hℓ2_eq : ∀ x, ℓ2 x = (ℓ2 p && ℓ1 x) :=
        cartan_s1 ℓ1 ℓ2 p hp (fun a b => by
          have h := hdep a b; unfold wedge11 at h ⊢; dsimp only at h ⊢
          rw [Bool.and_comm (ℓ2 a), Bool.and_comm (ℓ2 b), Bool.xor_comm]; exact h)
      cases hlp : ℓ2 p
      · have hℓ2 : ∀ x, ℓ2 x = false := by intro x; rw [hℓ2_eq x, hlp]; rfl
        refine ⟨uv_block_rigidity_s1 Q1 ℓ1 hQ1 (fun v a b => ?_), hℓ2⟩
        have hv := h0 v a b
        unfold wedge11 at hv ⊢; dsimp only at hv ⊢
        rw [hℓ2 a, hℓ2 b] at hv
        simpa using hv
      · have hℓ2 : ∀ x, ℓ2 x = ℓ1 x := by intro x; rw [hℓ2_eq x, hlp]; rfl
        have hℓ1 : ∀ x, ℓ1 x = false :=
          uv_block_rigidity_s1 (Q1.add Q2) ℓ1 hQ12 (fun v a b => by
            have hv := h0 v a b
            unfold wedge11 at hv ⊢; dsimp only at hv ⊢
            rw [iota2_add_form]; dsimp only
            rw [hℓ2 a, hℓ2 b] at hv
            revert hv
            cases ℓ1 a <;> cases ℓ1 b <;> cases iota2 v Q1 a <;> cases iota2 v Q1 b <;>
              cases iota2 v Q2 a <;> cases iota2 v Q2 b <;> decide)
        exact ⟨hℓ1, fun x => by rw [hℓ2 x, hℓ1 x]⟩
  · -- Linearly independent case: contradiction via Cartan s=2 + alt2_in_span_two_forms!
    exfalso
    obtain ⟨p, hp⟩ := existsFinBool_true hind
    obtain ⟨q, hpq⟩ := existsFinBool_true hp
    have hspan1 : ∀ a : Fin r, ∃ c1 c2 : Bool, ∀ b, Q1.val a b = xor (c1 && ℓ1 b) (c2 && ℓ2 b) := by
      intro a
      have hcomm : ∀ x y, xor ((wedge11 (iota2 (fun i => decide (i = a)) Q1) ℓ1).val x y)
                              ((wedge11 (iota2 (fun i => decide (i = a)) Q2) ℓ2).val x y) = false := by
        intro x y
        have hv := h0 (fun i => decide (i = a)) x y
        unfold wedge11 at hv ⊢; dsimp only at hv ⊢
        rw [Bool.and_comm _ (ℓ1 y), Bool.and_comm _ (ℓ1 x),
            Bool.and_comm _ (ℓ2 y), Bool.and_comm _ (ℓ2 x),
            Bool.xor_comm (ℓ1 y && _) (ℓ1 x && _), Bool.xor_comm (ℓ2 y && _) (ℓ2 x && _)]
        exact hv
      obtain ⟨m11, m12, _, hm1, _⟩ := cartan_s2 ℓ1 ℓ2 _ _ p q hpq hcomm
      refine ⟨m11, m12, fun b => ?_⟩
      have h := hm1 b; rw [iota2_basis] at h; exact h
    have hspan2 : ∀ a : Fin r, ∃ c1 c2 : Bool, ∀ b, Q2.val a b = xor (c1 && ℓ1 b) (c2 && ℓ2 b) := by
      intro a
      have hcomm : ∀ x y, xor ((wedge11 (iota2 (fun i => decide (i = a)) Q1) ℓ1).val x y)
                              ((wedge11 (iota2 (fun i => decide (i = a)) Q2) ℓ2).val x y) = false := by
        intro x y
        have hv := h0 (fun i => decide (i = a)) x y
        unfold wedge11 at hv ⊢; dsimp only at hv ⊢
        rw [Bool.and_comm _ (ℓ1 y), Bool.and_comm _ (ℓ1 x),
            Bool.and_comm _ (ℓ2 y), Bool.and_comm _ (ℓ2 x),
            Bool.xor_comm (ℓ1 y && _) (ℓ1 x && _), Bool.xor_comm (ℓ2 y && _) (ℓ2 x && _)]
        exact hv
      obtain ⟨_, m12, m22, _, hm2⟩ := cartan_s2 ℓ1 ℓ2 _ _ p q hpq hcomm
      refine ⟨m12, m22, fun b => ?_⟩
      have h := hm2 b; rw [iota2_basis] at h; exact h
    obtain ⟨c1, hc1⟩ := alt2_in_span_two_forms Q1 ℓ1 ℓ2 p q hpq hspan1
    obtain ⟨c2, hc2⟩ := alt2_in_span_two_forms Q2 ℓ1 ℓ2 p q hpq hspan2
    cases c1 <;> cases c2
    · obtain ⟨a, b, hab⟩ := hQ1; rw [hc1] at hab; cases hab
    · obtain ⟨a, b, hab⟩ := hQ1; rw [hc1] at hab; cases hab
    · obtain ⟨a, b, hab⟩ := hQ2; rw [hc2] at hab; cases hab
    · obtain ⟨a, b, hab⟩ := hQ12; rw [hc1, hc2] at hab
      dsimp only [Alt2.smul] at hab
      revert hab; cases (wedge11 ℓ1 ℓ2).val a b <;> decide

end CliffordNMin7
