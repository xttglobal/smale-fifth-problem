/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Poles
import Smale5.Siegel

/-!
# Step D5: the parametrisation search, and the passage from parametrisations to points

* `polyBox D H`: integer polynomials of degree `< D` with coefficients in `(-H, H)` (Poulakis's box).
* `paramSet f`: for each quadruple `g` in Poulakis's box, at most one reduced parametrisation of
  the form `(λ₁ g₀/g₁, λ₂ g₂/g₃)` on the curve (chosen when one exists). Its cardinality is at
  most that of the box.
* `point_of_intValues`: a parametrisation on the curve taking integral values at a regular point
  gives an integer point (Lemma 2.4(iv) with Lemma 2.6(i)).
-/

noncomputable section

open Polynomial IntermediateField

namespace Smale5

/-! ### Poulakis's box -/

/-- Integer polynomials of degree `< D` with coefficients in `(-H, H)`. -/
def polyBox (D H : ℕ) : Finset ℤ[X] :=
  (Fintype.piFinset fun _ : Fin D => Finset.Ioo (-(H : ℤ)) H).image
    fun c => ∑ i : Fin D, C (c i) * X ^ (i : ℕ)

lemma mem_polyBox {D H : ℕ} {p : ℤ[X]} (hd : p.natDegree < D)
    (hc : ∀ k, (p.coeff k).natAbs < H) : p ∈ polyBox D H := by
  refine Finset.mem_image.2 ⟨fun i => p.coeff i, Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
  · have := hc i
    rw [Finset.mem_Ioo]
    constructor <;> omega
  · show ∑ i : Fin D, C (p.coeff i) * X ^ (i : ℕ) = p
    rw [Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i) D]
    conv_rhs => rw [p.as_sum_range' D hd]
    exact Finset.sum_congr rfl fun i _ => C_mul_X_pow_eq_monomial

lemma card_polyBox_le (D H : ℕ) : (polyBox D H).card ≤ (2 * H) ^ D := by
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Ioo]
  apply Nat.pow_le_pow_left
  omega

/-- Quadruples of polynomials from Poulakis's box. -/
def quadBox (D H : ℕ) : Finset (Fin 4 → ℤ[X]) := Fintype.piFinset fun _ => polyBox D H

lemma card_quadBox_le (D H : ℕ) : (quadBox D H).card ≤ ((2 * H) ^ D) ^ 4 := by
  rw [quadBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_left (card_polyBox_le D H) 4

/-! ### Reduction to lowest terms -/

lemma zsmul_eq_C_mul' (n : ℤ) (p : ℚ[X]) : n • p = C (n : ℚ) * p := by
  rw [zsmul_eq_mul, map_intCast]

lemma exists_int_multiple (q : ℚ[X]) :
    ∃ (c : ℤ) (a : ℤ[X]), c ≠ 0 ∧ a.map (Int.castRingHom ℚ) = C (c : ℚ) * q := by
  obtain ⟨c, hcM, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
  refine ⟨c, IsLocalization.integerNormalization (nonZeroDivisors ℤ) q,
    nonZeroDivisors.ne_zero hcM, ?_⟩
  rw [← zsmul_eq_C_mul']
  first
  | exact hc
  | simpa [algebraMap_int_eq] using hc
  | (rw [algebraMap_int_eq] at hc; rw [← hc, Algebra.smul_def, Polynomial.algebraMap_apply,
      algebraMap_int_eq, eq_intCast, ← C_eq_intCast, zsmul_eq_C_mul']; rfl)

lemma exists_lowestTerms (P : RatFunc ℚ) :
    ∃ (a b : ℤ[X]) (m : ℕ), LowestTerms a b m ∧ ratOf a b = P := by
  obtain ⟨c₁, a, hc₁, ha₀⟩ := exists_int_multiple P.num
  obtain ⟨c₂, b, hc₂, hb₀⟩ := exists_int_multiple P.denom
  have hinj : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _
  have hden : P.denom ≠ 0 := P.denom_ne_zero
  have hκ : (c₁ : ℚ) * c₂ ≠ 0 := mul_ne_zero (by exact_mod_cast hc₁) (by exact_mod_cast hc₂)
  have ha : (C c₂ * a).map (Int.castRingHom ℚ) = C ((c₁ : ℚ) * c₂) * P.num := by
    rw [Polynomial.map_mul, Polynomial.map_C, ha₀, eq_intCast, ← mul_assoc, ← C_mul,
      mul_comm (c₂ : ℚ)]
  have hb : (C c₁ * b).map (Int.castRingHom ℚ) = C ((c₁ : ℚ) * c₂) * P.denom := by
    rw [Polynomial.map_mul, Polynomial.map_C, hb₀, eq_intCast, ← mul_assoc, ← C_mul]
  have hda : (C c₂ * a).natDegree = P.num.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj, ha, natDegree_C_mul hκ]
  have hdb : (C c₁ * b).natDegree = P.denom.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj, hb, natDegree_C_mul hκ]
  have hcoeff : ∀ (p : ℤ[X]) (q : ℚ[X]), p.map (Int.castRingHom ℚ) = C ((c₁ : ℚ) * c₂) * q →
      ∀ k, (p.coeff k ≠ 0 ↔ q.coeff k ≠ 0) := by
    intro p q hpq k
    have := congrArg (fun r => r.coeff k) hpq
    simp only [coeff_map, coeff_C_mul, eq_intCast] at this
    constructor
    · intro h h0; rw [h0, mul_zero] at this; exact h (Int.cast_eq_zero.1 this)
    · intro h h0; rw [h0, Int.cast_zero] at this
      exact h ((mul_eq_zero.1 this.symm).resolve_left hκ)
  refine ⟨C c₂ * a, C c₁ * b, max P.num.natDegree P.denom.natDegree,
    ⟨by rw [hda]; exact le_max_left _ _, by rw [hdb]; exact le_max_right _ _, ?_, ?_, ?_⟩, ?_⟩
  · by_cases hm : P.num.natDegree ≤ P.denom.natDegree
    · right
      rw [hcoeff _ _ hb, max_eq_right hm]
      exact mt leadingCoeff_eq_zero.1 hden
    · left
      push_neg at hm
      have hnum : P.num ≠ 0 := by
        intro h; rw [h, natDegree_zero] at hm; omega
      rw [hcoeff _ _ ha, max_eq_left hm.le]
      exact mt leadingCoeff_eq_zero.1 hnum
  · intro h0
    apply hden
    have := hb
    rw [h0, Polynomial.map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (by rw [C_eq_zero]; exact hκ)
  · rw [ha, hb]
    obtain ⟨s, t, hst⟩ := P.isCoprime_num_denom
    refine ⟨C ((c₁ : ℚ) * c₂)⁻¹ * s, C ((c₁ : ℚ) * c₂)⁻¹ * t, ?_⟩
    have hk : C ((c₁ : ℚ) * c₂)⁻¹ * C ((c₁ : ℚ) * c₂) = (1 : ℚ[X]) := by
      rw [← C_mul, inv_mul_cancel₀ hκ, C_1]
    linear_combination (s * P.num + t * P.denom) * hk + hst
  · rw [ratOf, ha, hb, map_mul (algebraMap ℚ[X] (RatFunc ℚ)),
      map_mul (algebraMap ℚ[X] (RatFunc ℚ)), mul_div_mul_left _ _ (by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))]
      exact C_ne_zero.2 hκ)]
    exact P.num_div_denom

/-! ### The parametrisations attached to Poulakis's box -/

/-- `w` is a reduced parametrisation of `f = 0` of the form `(λ₁ g₀/g₁, λ₂ g₂/g₃)`. -/
def ParamCand (f : MvPolynomial (Fin 2) ℤ) (g : Fin 4 → ℤ[X]) (w : IParam) : Prop :=
  w.Reduced ∧ w.OnCurve f ∧ ∃ l₁ l₂ : ℚ, l₁ ≠ 0 ∧ l₂ ≠ 0 ∧
    w.P = RatFunc.C l₁ * ratOf (g 0) (g 1) ∧ w.Q = RatFunc.C l₂ * ratOf (g 2) (g 3)

open Classical in
/-- One chosen candidate for `g`, if there is one. -/
def paramOf (f : MvPolynomial (Fin 2) ℤ) (g : Fin 4 → ℤ[X]) : Option IParam :=
  if h : ∃ w, ParamCand f g w then some h.choose else none

open Classical in
/-- **Step D5.** The parametrisations searched: one per quadruple of Poulakis's box. -/
def paramSet (f : MvPolynomial (Fin 2) ℤ) : Finset IParam :=
  (quadBox (poulakisDegBound f.totalDegree) (poulakisHtBound f.totalDegree (ht f))).biUnion
    fun g => (paramOf f g).toFinset

lemma card_paramSet_le (f : MvPolynomial (Fin 2) ℤ) :
    (paramSet f).card ≤
      ((2 * poulakisHtBound f.totalDegree (ht f)) ^ poulakisDegBound f.totalDegree) ^ 4 := by
  classical
  refine (Finset.card_biUnion_le).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun g _ => ?_).trans ?_
  · cases h : paramOf f g <;> simp
  · simpa using card_quadBox_le _ _

lemma mem_paramSet {f : MvPolynomial (Fin 2) ℤ} {w : IParam} (hw : w ∈ paramSet f) :
    ∃ g, ParamCand f g w := by
  classical
  obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.1 hw
  unfold paramOf at hg
  split_ifs at hg with h
  · simp only [Option.toFinset_some, Finset.mem_singleton] at hg
    exact ⟨g, hg ▸ h.choose_spec⟩
  · simp at hg

lemma algebraMap_rat_eq_C (a : ℚ) : algebraMap ℚ (RatFunc ℚ) a = RatFunc.C a := by
  have : algebraMap ℚ (RatFunc ℚ) = RatFunc.C := Subsingleton.elim _ _
  rw [this]

lemma adjoin_scale (x y : RatFunc ℚ) {l₁ l₂ : ℚ} (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) :
    ℚ⟮RatFunc.C l₁ * x, RatFunc.C l₂ * y⟯ = ℚ⟮x, y⟯ := by
  have hC : ∀ (E : IntermediateField ℚ (RatFunc ℚ)) (l : ℚ), RatFunc.C l ∈ E := fun E l => by
    rw [← algebraMap_rat_eq_C]; exact E.algebraMap_mem l
  apply le_antisymm
  · rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨mul_mem (hC _ _) (subset_adjoin _ _ (Set.mem_insert _ _)),
      mul_mem (hC _ _) (subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
  · rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    constructor
    · have hx : RatFunc.C l₁ * x ∈ ℚ⟮RatFunc.C l₁ * x, RatFunc.C l₂ * y⟯ :=
        subset_adjoin _ _ (Set.mem_insert _ _)
      have := mul_mem (hC _ l₁⁻¹) hx
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ h₁, map_one, one_mul] at this
    · have hy : RatFunc.C l₂ * y ∈ ℚ⟮RatFunc.C l₁ * x, RatFunc.C l₂ * y⟯ :=
        subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have := mul_mem (hC _ l₂⁻¹) hy
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ h₂, map_one, one_mul] at this

/-- **Completeness of D5.** The output of (H2) yields a reduced birational parametrisation in
`paramSet f`. -/
theorem exists_mem_paramSet (f : MvPolynomial (Fin 2) ℤ) (g : Fin 4 → ℤ[X])
    (hdeg : ∀ i, (g i).natDegree < poulakisDegBound f.totalDegree)
    (hht : ∀ i k, ((g i).coeff k).natAbs < poulakisHtBound f.totalDegree (ht f))
    {l₁ l₂ : ℚ} (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0)
    (hon : MvPolynomial.aeval ![RatFunc.C l₁ * ratOf (g 0) (g 1), RatFunc.C l₂ * ratOf (g 2) (g 3)]
      (toQ f) = 0)
    (hbir : ℚ⟮RatFunc.C l₁ * ratOf (g 0) (g 1), RatFunc.C l₂ * ratOf (g 2) (g 3)⟯ = ⊤) :
    ∃ w ∈ paramSet f, w.Reduced ∧ w.OnCurve f ∧ w.Birational := by
  classical
  obtain ⟨a, b, m, hab, hP⟩ := exists_lowestTerms (RatFunc.C l₁ * ratOf (g 0) (g 1))
  obtain ⟨a', b', m', hab', hQ⟩ := exists_lowestTerms (RatFunc.C l₂ * ratOf (g 2) (g 3))
  have hex : ∃ w, ParamCand f g w :=
    ⟨⟨a, b, m, a', b', m'⟩, ⟨hab, hab'⟩, by
      simp only [IParam.OnCurve, IParam.P, IParam.Q]; rw [hP, hQ]; exact hon,
      l₁, l₂, h₁, h₂, hP, hQ⟩
  have hmem : hex.choose ∈ paramSet f := by
    refine Finset.mem_biUnion.2 ⟨g, Fintype.mem_piFinset.2 fun i => mem_polyBox (hdeg i) (hht i), ?_⟩
    simp [paramOf, hex]
  obtain ⟨hred, hon', k₁, k₂, hk₁, hk₂, ePk, eQk⟩ := hex.choose_spec
  refine ⟨hex.choose, hmem, hred, hon', ?_⟩
  unfold IParam.Birational
  rw [ePk, eQk, adjoin_scale _ _ hk₁ hk₂]
  rw [adjoin_scale _ _ h₁ h₂] at hbir
  exact hbir

/-! ### From a parametrisation with integral values to an integer point -/

lemma clear_term {K : Type*} [Field K] (c A B A' B' : K) (hB : B ≠ 0) (hB' : B' ≠ 0) {D i j : ℕ}
    (hi : i ≤ D) (hj : j ≤ D) :
    c * ((A / B) ^ i * (A' / B') ^ j) * (B ^ D * B' ^ D) =
      c * (A ^ i * B ^ (D - i)) * (A' ^ j * B' ^ (D - j)) := by
  rw [← pow_mul_pow_sub B hi, ← pow_mul_pow_sub B' hj, div_pow, div_pow]
  have h1 : B ^ i ≠ 0 := pow_ne_zero _ hB
  have h2 : B' ^ j ≠ 0 := pow_ne_zero _ hB'
  field_simp

lemma hev_term (a b a' b' : ℚ[X]) {m m' : ℕ} (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m)
    (ha' : a'.natDegree ≤ m') (hb' : b'.natDegree ≤ m') {D i j : ℕ} (hi : i ≤ D) (hj : j ≤ D)
    (c u v : ℚ) :
    hev (C c * (a ^ i * b ^ (D - i)) * (a' ^ j * b' ^ (D - j))) (D * m + D * m') u v =
      c * (hev a m u v ^ i * hev b m u v ^ (D - i)) *
        (hev a' m' u v ^ j * hev b' m' u v ^ (D - j)) := by
  have e1 : D * m = m * i + m * (D - i) := by rw [← mul_add, Nat.add_sub_cancel' hi, mul_comm]
  have e2 : D * m' = m' * j + m' * (D - j) := by rw [← mul_add, Nat.add_sub_cancel' hj, mul_comm]
  have dp : ∀ (p : ℚ[X]) (n k : ℕ), p.natDegree ≤ n → (p ^ k).natDegree ≤ n * k :=
    fun p n k hp => by rw [mul_comm]; exact natDegree_pow_le_of_le k hp
  rw [mul_assoc, hev_C_mul, e1, e2,
    hev_mul _ _ (natDegree_mul_le.trans (add_le_add (dp a m i ha) (dp b m _ hb)))
      (natDegree_mul_le.trans (add_le_add (dp a' m' j ha') (dp b' m' _ hb'))),
    hev_mul _ _ (dp a m i ha) (dp b m _ hb), hev_mul _ _ (dp a' m' j ha') (dp b' m' _ hb'),
    hev_pow a ha, hev_pow b hb, hev_pow a' ha', hev_pow b' hb']
  ring

/-- Clearing denominators in `F(a/b, a'/b') = 0` and evaluating the binary forms at `(u, v)`. -/
lemma eval_eq_zero_of_param (F : MvPolynomial (Fin 2) ℚ) (a b a' b' : ℚ[X]) {m m' : ℕ}
    (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m) (ha' : a'.natDegree ≤ m')
    (hb' : b'.natDegree ≤ m') (hb0 : b ≠ 0) (hb0' : b' ≠ 0)
    (hon : MvPolynomial.aeval ![algebraMap ℚ[X] (RatFunc ℚ) a / algebraMap ℚ[X] (RatFunc ℚ) b,
      algebraMap ℚ[X] (RatFunc ℚ) a' / algebraMap ℚ[X] (RatFunc ℚ) b'] F = 0)
    (u v x y : ℚ) (hβ : hev b m u v ≠ 0) (hβ' : hev b' m' u v ≠ 0)
    (hα : hev a m u v = x * hev b m u v) (hα' : hev a' m' u v = y * hev b' m' u v) :
    MvPolynomial.eval ![x, y] F = 0 := by
  classical
  have hι : Function.Injective (algebraMap ℚ[X] (RatFunc ℚ)) := IsFractionRing.injective _ _
  have hB : algebraMap ℚ[X] (RatFunc ℚ) b ≠ 0 := by rwa [Ne, map_eq_zero_iff _ hι]
  have hB' : algebraMap ℚ[X] (RatFunc ℚ) b' ≠ 0 := by rwa [Ne, map_eq_zero_iff _ hι]
  set D := F.totalDegree
  have hle : ∀ s ∈ F.support, s 0 ≤ D ∧ s 1 ≤ D := by
    intro s hs
    have h1 := MvPolynomial.le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h1
    omega
  have key : ∑ s ∈ F.support, RatFunc.C (F.coeff s) *
      ((algebraMap ℚ[X] (RatFunc ℚ) a / algebraMap ℚ[X] (RatFunc ℚ) b) ^ (s 0) *
        (algebraMap ℚ[X] (RatFunc ℚ) a' / algebraMap ℚ[X] (RatFunc ℚ) b') ^ (s 1)) = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hon
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      algebraMap_rat_eq_C] using hon
  have hΦ : ∑ s ∈ F.support, C (F.coeff s) * (a ^ (s 0) * b ^ (D - s 0)) *
      (a' ^ (s 1) * b' ^ (D - s 1)) = 0 := by
    apply hι
    rw [map_zero, map_sum]
    calc _ = (∑ s ∈ F.support, RatFunc.C (F.coeff s) *
          ((algebraMap ℚ[X] (RatFunc ℚ) a / algebraMap ℚ[X] (RatFunc ℚ) b) ^ (s 0) *
            (algebraMap ℚ[X] (RatFunc ℚ) a' / algebraMap ℚ[X] (RatFunc ℚ) b') ^ (s 1))) *
          (algebraMap ℚ[X] (RatFunc ℚ) b ^ D * algebraMap ℚ[X] (RatFunc ℚ) b' ^ D) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s hs => ?_
          obtain ⟨h0, h1⟩ := hle s hs
          rw [clear_term _ _ _ _ _ hB hB' h0 h1]
          simp only [map_mul, map_pow, RatFunc.algebraMap_C]
      _ = 0 := by rw [key, zero_mul]
  have hval := congrArg (fun p => hev p (D * m + D * m') u v) hΦ
  simp only [hev_sum, hev_zero] at hval
  have hterms : ∑ s ∈ F.support, hev (C (F.coeff s) * (a ^ (s 0) * b ^ (D - s 0)) *
      (a' ^ (s 1) * b' ^ (D - s 1))) (D * m + D * m') u v =
      ∑ s ∈ F.support, F.coeff s * (hev a m u v ^ (s 0) * hev b m u v ^ (D - s 0)) *
        (hev a' m' u v ^ (s 1) * hev b' m' u v ^ (D - s 1)) :=
    Finset.sum_congr rfl fun s hs =>
      hev_term a b a' b' ha hb ha' hb' (hle s hs).1 (hle s hs).2 (F.coeff s) u v
  rw [hterms] at hval
  have hsum : ∑ s ∈ F.support, F.coeff s * (hev a m u v ^ (s 0) * hev b m u v ^ (D - s 0)) *
      (hev a' m' u v ^ (s 1) * hev b' m' u v ^ (D - s 1)) =
      MvPolynomial.eval ![x, y] F * (hev b m u v ^ D * hev b' m' u v ^ D) := by
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨h0, h1⟩ := hle s hs
    rw [hα, hα', Fin.prod_univ_two, mul_pow, mul_pow, ← pow_mul_pow_sub (hev b m u v) h0,
      ← pow_mul_pow_sub (hev b' m' u v) h1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  rw [hsum] at hval
  exact (mul_eq_zero.1 hval).resolve_right (mul_ne_zero (pow_ne_zero _ hβ) (pow_ne_zero _ hβ'))

/-- **Soundness of D5–D6.** A reduced parametrisation on the curve with integral values at a
point where both denominators are nonzero gives an integer zero (Lemma 2.4(iv)). -/
theorem point_of_intValues {f : MvPolynomial (Fin 2) ℤ} {w : IParam} (hw : w.Reduced)
    (hon : w.OnCurve f) (h : IntValues w) : HasIntZero f := by
  obtain ⟨⟨ha, hb, -, hb0, -⟩, ⟨ha', hb', -, hb0', -⟩⟩ := hw
  obtain ⟨u, v, hB, hB', ⟨x, hx⟩, ⟨y, hy⟩⟩ := h
  have hinj := RingHom.injective_int (Int.castRingHom ℚ)
  refine ⟨x, y, ?_⟩
  have := eval_eq_zero_of_param (toQ f) (w.a.map (Int.castRingHom ℚ)) (w.b.map (Int.castRingHom ℚ))
    (w.a'.map (Int.castRingHom ℚ)) (w.b'.map (Int.castRingHom ℚ)) (natDegree_map_le.trans ha)
    (natDegree_map_le.trans hb) (natDegree_map_le.trans ha') (natDegree_map_le.trans hb')
    ((Polynomial.map_ne_zero_iff hinj).2 hb0) ((Polynomial.map_ne_zero_iff hinj).2 hb0') hon
    (u : ℚ) (v : ℚ) (x : ℚ) (y : ℚ)
    (by rw [← hev_cast]; exact_mod_cast hB) (by rw [← hev_cast]; exact_mod_cast hB')
    (by rw [← hev_cast, ← hev_cast, hx]; push_cast; ring)
    (by rw [← hev_cast, ← hev_cast, hy]; push_cast; ring)
  rw [eval_toQ_pair] at this
  exact_mod_cast this

end Smale5
