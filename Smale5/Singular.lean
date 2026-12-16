/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Siegel

/-!
# Lemma 2.3 (step D3): singular integer points

View `g ∈ ℚ[x, y]` as a polynomial in `x` over `ℚ[y]` (`biv g`). For `g` irreducible with `x`
occurring, `R(y) = Res_x(g, ∂g/∂x) ∈ ℚ[y]` is nonzero, and every singular point `(a, b)` has
`R(b) = 0`. (Part I of the paper uses `Res_y(g, ∂g/∂x)`; the roles of the variables are immaterial.)
-/

noncomputable section

open Polynomial

namespace Smale5

/-- `ℚ[y] ≃ MvPolynomial (Fin 1) ℚ`, `X 0 ↦ y`. -/
def e1 : MvPolynomial (Fin 1) ℚ ≃ₐ[ℚ] ℚ[X] :=
  (MvPolynomial.finSuccEquiv ℚ 0).trans (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)))

/-- `ℚ[x, y] ≃ ℚ[y][x]`: `x` is the outer variable. -/
def bivEquiv : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] ℚ[X][X] :=
  (MvPolynomial.finSuccEquiv ℚ 1).trans (Polynomial.mapAlgEquiv e1)

lemma e1_X : e1 (MvPolynomial.X 0) = X := by
  simp [e1, MvPolynomial.finSuccEquiv_X_zero]

lemma bivEquiv_X0 : bivEquiv (MvPolynomial.X 0) = X := by
  simp [bivEquiv, MvPolynomial.finSuccEquiv_X_zero]

lemma bivEquiv_X1 : bivEquiv (MvPolynomial.X 1) = C X := by
  have : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.X (Fin.succ 0) := rfl
  rw [this, bivEquiv, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_succ]
  simp [e1_X]

lemma bivEquiv_C (r : ℚ) : bivEquiv (MvPolynomial.C r) = C (C r) := by
  have := bivEquiv.commutes r
  simpa using this

lemma natDegree_bivEquiv (g : MvPolynomial (Fin 2) ℚ) :
    (bivEquiv g).natDegree = g.degreeOf 0 := by
  simp only [bivEquiv, AlgEquiv.trans_apply, coe_mapAlgEquiv]
  rw [natDegree_map_eq_of_injective, MvPolynomial.natDegree_finSuccEquiv]
  exact e1.injective

/-- Evaluation through `bivEquiv`. -/
lemma eval_bivEquiv (g : MvPolynomial (Fin 2) ℚ) (a b : ℚ) :
    ((bivEquiv g).map (evalRingHom b)).eval a = MvPolynomial.eval ![a, b] g := by
  have : (evalRingHom a).comp ((mapRingHom (evalRingHom b)).comp bivEquiv.toRingHom) =
      MvPolynomial.eval ![a, b] := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [bivEquiv_C]
    · intro i; fin_cases i
      · simp [bivEquiv_X0]
      · simp [bivEquiv_X1]
  exact congrArg (fun φ => φ g) this

/-- `∂/∂x` corresponds to the derivative in the outer variable. -/
lemma bivEquiv_pderiv (g : MvPolynomial (Fin 2) ℚ) :
    bivEquiv (MvPolynomial.pderiv 0 g) = derivative (bivEquiv g) := by
  induction g using MvPolynomial.induction_on with
  | C r => simp [bivEquiv_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      derivative_mul, hp]
    fin_cases i
    · simp [bivEquiv_X0]; ring
    · simp [bivEquiv_X1]; ring

/-- `R(y) = Res_x(g, ∂g/∂x)` for `g ∈ ℤ[x, y]`. -/
def singRes (g : MvPolynomial (Fin 2) ℤ) : ℚ[X] :=
  resultant (bivEquiv (toQ g)) (derivative (bivEquiv (toQ g)))

lemma singRes_eval_eq_zero (g : MvPolynomial (Fin 2) ℤ) (hdx : 1 ≤ (toQ g).degreeOf 0) {a b : ℚ}
    (h0 : MvPolynomial.eval ![a, b] (toQ g) = 0)
    (h1 : MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 0 (toQ g)) = 0) :
    (singRes g).eval b = 0 := by
  set G := bivEquiv (toQ g)
  have hG : G.natDegree ≠ 0 := by rw [natDegree_bivEquiv]; omega
  obtain ⟨p, q, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant G (derivative G) le_rfl le_rfl
    (Or.inl hG)
  have hG0 : (G.map (evalRingHom b)).eval a = 0 := by rw [eval_bivEquiv]; exact h0
  have hG1 : ((derivative G).map (evalRingHom b)).eval a = 0 := by
    rw [← bivEquiv_pderiv, eval_bivEquiv]; exact h1
  have := congrArg (fun r : ℚ[X][X] => (r.map (evalRingHom b)).eval a) e
  simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, Polynomial.map_C,
    eval_C, hG0, hG1, zero_mul, add_zero] at this
  rw [coe_evalRingHom] at this
  exact this.symm

/-- **Lemma 2.3.** For `g` irreducible over `ℚ` with `x` occurring, `R ≠ 0`. -/
lemma singRes_ne_zero (g : MvPolynomial (Fin 2) ℤ) (hirr : Irreducible (toQ g))
    (hdx : 1 ≤ (toQ g).degreeOf 0) : singRes g ≠ 0 := by
  set G := bivEquiv (toQ g)
  have hGirr : Irreducible G := (MulEquiv.irreducible_iff bivEquiv.toMulEquiv).2 hirr
  have hG : G.natDegree ≠ 0 := by rw [natDegree_bivEquiv]; omega
  have hprim : G.IsPrimitive := hGirr.isPrimitive hG
  set K := RatFunc ℚ
  set ι := algebraMap ℚ[X] K
  have hinj : Function.Injective ι := IsFractionRing.injective ℚ[X] K
  have hGK : Irreducible (G.map ι) := (hprim.irreducible_iff_irreducible_map_fraction_map).1 hGirr
  have hdG : derivative G ≠ 0 := fun h => hG (natDegree_eq_zero_of_derivative_eq_zero h)
  have hdlt : (derivative G).natDegree < G.natDegree :=
    natDegree_derivative_lt hG
  have hcop : IsCoprime (G.map ι) ((derivative G).map ι) := by
    rw [hGK.coprime_iff_not_dvd]
    intro hdvd
    have h1 := natDegree_le_of_dvd hdvd ((Polynomial.map_ne_zero_iff hinj).2 hdG)
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj] at h1
    omega
  intro h0
  have := resultant_ne_zero (G.map ι) ((derivative G).map ι) hcop
  apply this
  rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj, resultant_map_map]
  simpa [singRes, G] using congrArg ι h0

/-! ### The finite search of step D3 -/

/-- The integer roots of `p ∈ ℚ[T]`. -/
def intRoots (p : ℚ[X]) : Finset ℤ :=
  p.roots.toFinset.preimage (fun z : ℤ => (z : ℚ)) fun _ _ _ _ h => Int.cast_injective h

lemma mem_intRoots {p : ℚ[X]} (hp : p ≠ 0) {z : ℤ} : z ∈ intRoots p ↔ p.eval (z : ℚ) = 0 := by
  unfold intRoots
  exact Finset.mem_preimage.trans (Multiset.mem_toFinset.trans (mem_roots hp))

lemma card_intRoots_le (p : ℚ[X]) : (intRoots p).card ≤ p.natDegree := by
  classical
  refine le_trans ?_ ((Multiset.toFinset_card_le _).trans (card_roots' p))
  exact Finset.card_le_card_of_injOn (fun z : ℤ => (z : ℚ))
    (fun z hz => Finset.mem_preimage.1 hz) fun _ _ _ _ h => Int.cast_injective h

/-- The fibre `g(x, b) ∈ ℚ[x]`. -/
def fibre (g : MvPolynomial (Fin 2) ℤ) (b : ℤ) : ℚ[X] :=
  (bivEquiv (toQ g)).map (evalRingHom (b : ℚ))

lemma fibre_eval (g : MvPolynomial (Fin 2) ℤ) (a b : ℤ) :
    (fibre g b).eval (a : ℚ) = (MvPolynomial.eval ![a, b] g : ℚ) := by
  rw [fibre, eval_bivEquiv, eval_toQ_pair]

lemma natDegree_fibre_le (g : MvPolynomial (Fin 2) ℤ) (b : ℤ) :
    (fibre g b).natDegree ≤ (toQ g).degreeOf 0 :=
  natDegree_map_le.trans (natDegree_bivEquiv _).le

/-- **Step D3.** An integer root `b` of `R`, and in the fibre `y = b` either `x = 0` or an integer
root of `g(x, b)`. -/
def SingZero (g : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∃ b ∈ intRoots (singRes g), MvPolynomial.eval ![0, b] g = 0 ∨
    ∃ a ∈ intRoots (fibre g b), MvPolynomial.eval ![a, b] g = 0

lemma SingZero.hasIntZero {g : MvPolynomial (Fin 2) ℤ} (h : SingZero g) : HasIntZero g := by
  obtain ⟨b, -, h | ⟨a, -, h⟩⟩ := h
  exacts [⟨0, b, h⟩, ⟨a, b, h⟩]

/-- **Completeness of D3.** -/
lemma singZero_of_singular {g : MvPolynomial (Fin 2) ℤ} (hirr : Irreducible (toQ g))
    (hdx : 1 ≤ (toQ g).degreeOf 0) {a b : ℤ} (hab : MvPolynomial.eval ![a, b] g = 0)
    (h1 : MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (MvPolynomial.pderiv 0 (toQ g)) = 0) :
    SingZero g := by
  have h0 : MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (toQ g) = 0 := by
    rw [eval_toQ_pair, hab, Int.cast_zero]
  refine ⟨b, (mem_intRoots (singRes_ne_zero g hirr hdx)).2 (singRes_eval_eq_zero g hdx h0 h1), ?_⟩
  by_cases hF : fibre g b = 0
  · left
    have := fibre_eval g 0 b
    rw [hF, eval_zero] at this
    exact_mod_cast this.symm
  · right
    refine ⟨a, (mem_intRoots hF).2 ?_, hab⟩
    rw [fibre_eval, hab, Int.cast_zero]

end Smale5
