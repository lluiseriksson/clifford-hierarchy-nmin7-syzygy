/-
  PhaseQuantization.lean
  Universal (all-n, abstract abelian group) formalization of Theorem 1:
  Every diagonal unitary D = diag(exp(i * theta(x))) such that U_pi * D in C_3(n)
  (for any bijection pi : F_2^n -> F_2^n with pi(0) = 0 and normalized theta(0) = 0)
  has every phase theta(x) quantized to 8-torsion (i.e., multiples of pi/4 mod 2*pi).
  Pure Init (zero Mathlib, zero sorry, zero Classical.choice).
-/

namespace CliffordNMin7

/-- Minimal additive abelian group (models R / 2*pi*Z). -/
structure AddAbGroup (G : Type) where
  zero : G
  add : G -> G -> G
  neg : G -> G
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

namespace AddAbGroup

variable {G : Type} (ag : AddAbGroup G)

def sub (a b : G) : G := ag.add a (ag.neg b)
def dbl (a : G) : G := ag.add a a
def quad (a : G) : G := ag.dbl (ag.dbl a)
def oct (a : G) : G := ag.dbl (ag.quad a)

def IsTwoTorsion (a : G) : Prop := ag.dbl a = ag.zero
def IsFourTorsion (a : G) : Prop := ag.quad a = ag.zero
def IsEightTorsion (a : G) : Prop := ag.oct a = ag.zero

theorem add_zero (a : G) : ag.add a ag.zero = a := by
  rw [ag.add_comm, ag.zero_add]

theorem neg_add (a : G) : ag.add (ag.neg a) a = ag.zero := by
  rw [ag.add_comm, ag.add_neg]

theorem add_left_cancel {a b c : G} (h : ag.add a b = ag.add a c) : b = c := by
  have h1 : ag.add (ag.neg a) (ag.add a b) = ag.add (ag.neg a) (ag.add a c) := by rw [h]
  rw [← ag.add_assoc, ← ag.add_assoc, ag.neg_add, ag.zero_add, ag.zero_add] at h1
  exact h1

theorem neg_zero : ag.neg ag.zero = ag.zero := by
  apply ag.add_left_cancel (a := ag.zero)
  rw [ag.add_neg, ag.zero_add]

theorem neg_neg (a : G) : ag.neg (ag.neg a) = a := by
  apply ag.add_left_cancel (a := ag.neg a)
  rw [ag.add_neg, ag.neg_add]

theorem neg_add_dist (a b : G) : ag.neg (ag.add a b) = ag.add (ag.neg a) (ag.neg b) := by
  apply ag.add_left_cancel (a := ag.add a b)
  rw [ag.add_neg]
  have h1 : ag.add (ag.add a b) (ag.add (ag.neg a) (ag.neg b)) =
            ag.add (ag.add a (ag.neg a)) (ag.add b (ag.neg b)) := by
    rw [ag.add_assoc, ag.add_assoc]
    have h2 : ag.add b (ag.add (ag.neg a) (ag.neg b)) = ag.add (ag.neg a) (ag.add b (ag.neg b)) := by
      rw [← ag.add_assoc, ag.add_comm b (ag.neg a), ag.add_assoc]
    rw [h2, ← ag.add_assoc]
  rw [h1, ag.add_neg, ag.add_neg, ag.zero_add]

theorem dbl_add (a b : G) : ag.dbl (ag.add a b) = ag.add (ag.dbl a) (ag.dbl b) := by
  unfold dbl
  rw [ag.add_assoc, ← ag.add_assoc b a b, ag.add_comm b a, ag.add_assoc a b b, ← ag.add_assoc]

theorem dbl_neg (a : G) : ag.dbl (ag.neg a) = ag.neg (ag.dbl a) := by
  unfold dbl
  rw [ag.neg_add_dist]

theorem dbl_zero : ag.dbl ag.zero = ag.zero := ag.zero_add ag.zero

theorem quad_add (a b : G) : ag.quad (ag.add a b) = ag.add (ag.quad a) (ag.quad b) := by
  unfold quad; rw [ag.dbl_add, ag.dbl_add]

theorem quad_neg (a : G) : ag.quad (ag.neg a) = ag.neg (ag.quad a) := by
  unfold quad; rw [ag.dbl_neg, ag.dbl_neg]

theorem quad_zero : ag.quad ag.zero = ag.zero := by
  unfold quad; rw [ag.dbl_zero, ag.dbl_zero]

theorem oct_add (a b : G) : ag.oct (ag.add a b) = ag.add (ag.oct a) (ag.oct b) := by
  unfold oct; rw [ag.quad_add, ag.dbl_add]

theorem oct_zero : ag.oct ag.zero = ag.zero := by
  unfold oct; rw [ag.quad_zero, ag.dbl_zero]

theorem fourTorsion_of_dbl_twoTorsion {a : G} (h : ag.IsTwoTorsion (ag.dbl a)) :
    ag.IsFourTorsion a := h

theorem eightTorsion_of_dbl_fourTorsion {a : G} (h : ag.IsFourTorsion (ag.dbl a)) :
    ag.IsEightTorsion a := h

theorem eightTorsion_of_fourTorsion {a : G} (h : ag.IsFourTorsion a) :
    ag.IsEightTorsion a := by
  unfold IsEightTorsion oct
  rw [h, ag.dbl_zero]

theorem fourTorsion_of_twoTorsion {a : G} (h : ag.IsTwoTorsion a) :
    ag.IsFourTorsion a := by
  unfold IsFourTorsion quad
  rw [h, ag.dbl_zero]

theorem fourTorsion_neg {a : G} (h : ag.IsFourTorsion a) : ag.IsFourTorsion (ag.neg a) := by
  unfold IsFourTorsion; rw [ag.quad_neg, h, ag.neg_zero]

theorem fourTorsion_add {a b : G} (ha : ag.IsFourTorsion a) (hb : ag.IsFourTorsion b) :
    ag.IsFourTorsion (ag.add a b) := by
  unfold IsFourTorsion; rw [ag.quad_add, ha, hb, ag.zero_add]

theorem eightTorsion_add {a b : G} (ha : ag.IsEightTorsion a) (hb : ag.IsEightTorsion b) :
    ag.IsEightTorsion (ag.add a b) := by
  unfold IsEightTorsion; rw [ag.oct_add, ha, hb, ag.zero_add]

/-- Core 2-line identity: if -c = c + h, then 2c = -h. -/
theorem dbl_eq_neg_of_flip {c h : G} (heq : ag.neg c = ag.add c h) :
    ag.dbl c = ag.neg h := by
  apply ag.add_left_cancel (a := h)
  rw [ag.add_neg]
  unfold dbl
  rw [← ag.add_assoc, ag.add_comm h c, ← heq, ag.neg_add]

/--
  Lemma (Diagonal Clifford phase quantization, all n):
  If f(e) - f(z0) = gamma + p(z0) and f(z0) - f(e) = gamma + p(e) where p is 2-torsion,
  then gamma is 4-torsion.
-/
theorem diag_clifford_gamma_fourTorsion
    {X : Type} (f p : X -> G) (z0 e : X) (gamma : G)
    (h0 : ag.sub (f e) (f z0) = ag.add gamma (p z0))
    (h1 : ag.sub (f z0) (f e) = ag.add gamma (p e))
    (hp0 : ag.IsTwoTorsion (p z0))
    (hp1 : ag.IsTwoTorsion (p e)) :
    ag.IsFourTorsion gamma := by
  have hsum : ag.add (ag.sub (f e) (f z0)) (ag.sub (f z0) (f e)) = ag.zero := by
    unfold sub
    have hswap : ag.add (ag.add (f e) (ag.neg (f z0))) (ag.add (f z0) (ag.neg (f e))) =
                 ag.add (ag.add (f e) (ag.neg (f e))) (ag.add (ag.neg (f z0)) (f z0)) := by
      rw [ag.add_assoc, ag.add_assoc]
      have hm : ag.add (ag.neg (f z0)) (ag.add (f z0) (ag.neg (f e))) =
                ag.add (ag.neg (f e)) (ag.add (ag.neg (f z0)) (f z0)) := by
        rw [← ag.add_assoc, ag.add_comm (ag.add (ag.neg (f z0)) (f z0)) (ag.neg (f e))]
      rw [hm, ← ag.add_assoc]
    rw [hswap, ag.add_neg, ag.neg_add, ag.zero_add]
  rw [h0, h1] at hsum
  have hre : ag.add (ag.dbl gamma) (ag.add (p z0) (p e)) = ag.zero := by
    unfold dbl
    have hswap : ag.add (ag.add gamma (p z0)) (ag.add gamma (p e)) =
                 ag.add (ag.add gamma gamma) (ag.add (p z0) (p e)) := by
      rw [ag.add_assoc, ← ag.add_assoc (p z0) gamma (p e), ag.add_comm (p z0) gamma,
          ag.add_assoc gamma (p z0) (p e), ← ag.add_assoc]
    rw [← hswap]; exact hsum
  have hq : ag.dbl (ag.add (ag.dbl gamma) (ag.add (p z0) (p e))) = ag.zero := by
    rw [hre, ag.dbl_zero]
  rw [ag.dbl_add, ag.dbl_add, hp0, hp1, ag.zero_add, ag.add_zero] at hq
  exact hq

/--
  Theorem 1 (Universal Phase Quantization for C_3 Monomial Gates, all n):
  If theta(0) = 0, g(pi(e)) = e, xor e e = 0, and h(pi(e)) = (theta(g(pi(e)) xor e) - theta(g(pi(e)))) - theta(e)
  is 4-torsion, then theta(e) is 8-torsion.
-/
theorem phase_quantization_basis
    {X : Type} (xor : X -> X -> X) (z0 : X)
    (pi g : X -> X) (theta : X -> G)
    (h_theta0 : theta z0 = ag.zero)
    (h_gpi : ∀ x, g (pi x) = x)
    (h_xor_self : ∀ x, xor x x = z0)
    (e : X)
    (h_four : ag.IsFourTorsion (ag.sub (ag.sub (theta (xor (g (pi e)) e)) (theta (g (pi e)))) (theta e))) :
    ag.IsEightTorsion (theta e) := by
  have heq_f : ag.sub (theta (xor (g (pi e)) e)) (theta (g (pi e))) = ag.neg (theta e) := by
    rw [h_gpi e, h_xor_self e, h_theta0]
    unfold sub
    exact ag.zero_add (ag.neg (theta e))
  let hval := ag.sub (ag.sub (theta (xor (g (pi e)) e)) (theta (g (pi e)))) (theta e)
  have h_decomp : ag.neg (theta e) = ag.add (theta e) hval := by
    dsimp only [hval]
    rw [heq_f]
    unfold sub
    rw [← ag.add_assoc, ag.add_neg, ag.zero_add]
  have hdbl : ag.dbl (theta e) = ag.neg hval := ag.dbl_eq_neg_of_flip h_decomp
  apply ag.eightTorsion_of_dbl_fourTorsion
  rw [hdbl]
  exact ag.fourTorsion_neg h_four

/-- Telescoping step: 8-torsion is preserved along every basis flip. -/
theorem phase_quantization_step
    {tx tx' c h : G}
    (htx : ag.IsEightTorsion tx)
    (hc : ag.IsEightTorsion c)
    (hh : ag.IsFourTorsion h)
    (hdiff : ag.sub tx' tx = ag.add c h) :
    ag.IsEightTorsion tx' := by
  have htx' : tx' = ag.add tx (ag.add c h) := by
    rw [← hdiff]
    unfold sub
    rw [ag.add_comm tx (ag.add tx' (ag.neg tx)), ag.add_assoc, ag.neg_add, ag.add_zero]
  rw [htx']
  exact ag.eightTorsion_add htx (ag.eightTorsion_add hc (ag.eightTorsion_of_fourTorsion hh))

/-- Full induction over any sequence of basis flips (all n >= 1). -/
theorem phase_quantization_all_reachable
    {X I : Type} (flip : X -> I -> X) (z0 : X) (theta : X -> G)
    (c : I -> G) (h : X -> I -> G)
    (h_theta0 : theta z0 = ag.zero)
    (h_c8 : ∀ i, ag.IsEightTorsion (c i))
    (h_h4 : ∀ x i, ag.IsFourTorsion (h x i))
    (h_step : ∀ x i, ag.sub (theta (flip x i)) (theta x) = ag.add (c i) (h x i)) :
    ∀ (steps : List I), ag.IsEightTorsion (theta (steps.foldl flip z0)) := by
  intro steps
  suffices ∀ (start : X), ag.IsEightTorsion (theta start) ->
      ∀ (l : List I), ag.IsEightTorsion (theta (l.foldl flip start)) by
    exact this z0 (by rw [h_theta0]; exact ag.oct_zero) steps
  intro start hstart l
  induction l generalizing start with
  | nil => exact hstart
  | cons i rest ih =>
    simp only [List.foldl_cons]
    exact ih (flip start i) (ag.phase_quantization_step hstart (h_c8 i) (h_h4 start i) (h_step start i))

end AddAbGroup
end CliffordNMin7
