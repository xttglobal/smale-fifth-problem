/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Param
import Smale5.Singular

/-!
# Theorem A: assembly

For `f ∈ ℤ[x, y]`, `f` has a zero in `ℤ²` iff `f = 0` or, for one of the (integer models of the)
irreducible factors `g` of `f` over `ℚ`, one of the finite conditions of steps D2–D6 holds:

* `BoxZero g` (D2, D4, and D5 for `δ = 1`): a zero in the box `[-R, R]²`, `R = (3 max(1, H(g)))^{δ^{2^{420}}}`;
* `SingZero g` (D3): a zero `(a, b)` with `b` an integer root of `Res_x(g, ∂g/∂x)`;
* `ParamZero g` (D5, D6): a parametrisation from Poulakis's box with at most two poles, and the
  finite check of D6.
-/

noncomputable section

open Polynomial

namespace Smale5

/-! ### Integer models of the irreducible factors over `ℚ` -/

/-- A common denominator of the coefficients of `q`. -/
def denProd (q : MvPolynomial (Fin 2) ℚ) : ℕ := ∏ s ∈ q.support, (q.coeff s).den

lemma denProd_ne_zero (q : MvPolynomial (Fin 2) ℚ) : (denProd q : ℚ) ≠ 0 := by
  have : 0 < denProd q := Finset.prod_pos fun s _ => (q.coeff s).den_pos
  exact_mod_cast this.ne'

/-- The integer polynomial `denProd q • q`. -/
def intModel (q : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℤ :=
  ∑ s ∈ q.support,
    MvPolynomial.monomial s (((denProd q / (q.coeff s).den : ℕ) : ℤ) * (q.coeff s).num)

lemma toQ_intModel (q : MvPolynomial (Fin 2) ℚ) :
    toQ (intModel q) = MvPolynomial.C (denProd q : ℚ) * q := by
  ext s
  rw [toQ, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, intModel, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Finset.sum_ite_eq]
  split_ifs with hs
  · have hd : (q.coeff s).den ∣ denProd q := Finset.dvd_prod_of_mem _ hs
    have hd0 : ((q.coeff s).den : ℚ) ≠ 0 := by exact_mod_cast (q.coeff s).den_nz
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div hd hd0, div_mul_eq_mul_div, mul_div_assoc, Rat.num_div_den]
  · have : q.coeff s = 0 := by
      by_contra h; exact hs (MvPolynomial.mem_support_iff.2 h)
    rw [this, mul_zero, map_zero]

lemma eval_intModel (q : MvPolynomial (Fin 2) ℚ) (a b : ℤ) :
    (MvPolynomial.eval ![a, b] (intModel q) : ℚ) =
      denProd q * MvPolynomial.eval ![(a : ℚ), (b : ℚ)] q := by
  rw [← eval_toQ_pair, toQ_intModel, MvPolynomial.eval_mul, MvPolynomial.eval_C]

lemma eval_intModel_eq_zero (q : MvPolynomial (Fin 2) ℚ) (a b : ℤ) :
    MvPolynomial.eval ![a, b] (intModel q) = 0 ↔ MvPolynomial.eval ![(a : ℚ), (b : ℚ)] q = 0 := by
  rw [← mul_right_inj' (denProd_ne_zero q), ← eval_intModel, mul_zero]
  exact Int.cast_eq_zero.symm

lemma irreducible_intModel {q : MvPolynomial (Fin 2) ℚ} (hq : Irreducible q) :
    Irreducible (toQ (intModel q)) := by
  rw [toQ_intModel]
  exact (irreducible_isUnit_mul ((Ne.isUnit (denProd_ne_zero q)).map MvPolynomial.C)).2 hq

lemma intModel_ne_zero {q : MvPolynomial (Fin 2) ℚ} (hq : q ≠ 0) : intModel q ≠ 0 := by
  intro h
  have := toQ_intModel q
  rw [h, toQ, map_zero] at this
  exact hq ((mul_eq_zero.1 this.symm).resolve_left
    (by rw [MvPolynomial.C_eq_zero]; exact denProd_ne_zero q))

open Classical in
/-- The integer models of the irreducible factors of `f` over `ℚ`. -/
def factorSet (f : MvPolynomial (Fin 2) ℤ) : Finset (MvPolynomial (Fin 2) ℤ) :=
  (UniqueFactorizationMonoid.factors (toQ f)).toFinset.image intModel

lemma mem_factorSet {f g : MvPolynomial (Fin 2) ℤ} (hg : g ∈ factorSet f) :
    ∃ q ∈ UniqueFactorizationMonoid.factors (toQ f), g = intModel q := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hg
  exact ⟨q, Multiset.mem_toFinset.1 hq, rfl⟩

lemma factorSet_irreducible {f g : MvPolynomial (Fin 2) ℤ} (hg : g ∈ factorSet f) :
    g ≠ 0 ∧ Irreducible (toQ g) := by
  obtain ⟨q, hq, rfl⟩ := mem_factorSet hg
  have hirr := UniqueFactorizationMonoid.irreducible_of_factor q hq
  exact ⟨intModel_ne_zero hirr.ne_zero, irreducible_intModel hirr⟩

lemma toQ_ne_zero {f : MvPolynomial (Fin 2) ℤ} (hf : f ≠ 0) : toQ f ≠ 0 := by
  intro h
  apply hf
  apply MvPolynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ))
  rw [map_zero]; exact h

lemma degreeOf_toQ (g : MvPolynomial (Fin 2) ℤ) (i : Fin 2) : (toQ g).degreeOf i = g.degreeOf i := by
  classical
  rw [MvPolynomial.degreeOf_def, MvPolynomial.degreeOf_def, toQ,
    MvPolynomial.degrees_map_of_injective _ (RingHom.injective_int _)]

lemma hasIntZero_of_factor {f g : MvPolynomial (Fin 2) ℤ} (hg : g ∈ factorSet f)
    (h : HasIntZero g) : HasIntZero f := by
  obtain ⟨q, hq, rfl⟩ := mem_factorSet hg
  obtain ⟨a, b, hab⟩ := h
  refine ⟨a, b, ?_⟩
  rw [eval_intModel_eq_zero] at hab
  obtain ⟨r, hr⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors hq
  have := congrArg (MvPolynomial.eval ![(a : ℚ), (b : ℚ)]) hr
  rw [MvPolynomial.eval_mul, hab, zero_mul, eval_toQ_pair] at this
  exact_mod_cast this

lemma exists_factor_of_hasIntZero {f : MvPolynomial (Fin 2) ℤ} (hf : f ≠ 0) {a b : ℤ}
    (hab : MvPolynomial.eval ![a, b] f = 0) :
    ∃ g ∈ factorSet f, MvPolynomial.eval ![a, b] g = 0 := by
  classical
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod (toQ_ne_zero hf)
  have h0 : MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (toQ f) = 0 := by
    rw [eval_toQ_pair, hab, Int.cast_zero]
  rw [← hu, MvPolynomial.eval_mul] at h0
  have hu0 : MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (u : MvPolynomial (Fin 2) ℚ) ≠ 0 :=
    ((u.isUnit).map (MvPolynomial.eval ![(a : ℚ), (b : ℚ)])).ne_zero
  have h1 := (mul_eq_zero.1 h0).resolve_right hu0
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h1
  obtain ⟨q, hq, hq0⟩ := h1
  refine ⟨intModel q, Finset.mem_image.2 ⟨q, Multiset.mem_toFinset.2 hq, rfl⟩, ?_⟩
  rw [eval_intModel_eq_zero]; exact hq0

/-- The number of irreducible factors is at most the degree. -/
lemma card_le_totalDegree_prod (s : Multiset (MvPolynomial (Fin 2) ℚ))
    (hs : ∀ x ∈ s, Irreducible x) : Multiset.card s ≤ s.prod.totalDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (by simp)
    have ih := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have hs0 : s.prod ≠ 0 :=
      Multiset.prod_ne_zero fun h => (hs 0 (Multiset.mem_cons_of_mem h)).ne_zero rfl
    have h1 : 1 ≤ a.totalDegree := by
      by_contra h
      have e := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (by omega : a.totalDegree = 0)
      apply ha.not_isUnit
      rw [e]
      refine (Ne.isUnit fun h0 => ha.ne_zero ?_).map MvPolynomial.C
      rw [e, h0, map_zero]
    rw [Multiset.card_cons, Multiset.prod_cons, MvPolynomial.totalDegree_mul_of_isDomain ha.ne_zero hs0]
    omega

lemma card_factorSet_le (f : MvPolynomial (Fin 2) ℤ) : (factorSet f).card ≤ f.totalDegree := by
  classical
  refine Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ?_)
  by_cases hf : f = 0
  · simp [hf, toQ]
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod (toQ_ne_zero hf)
  have hp0 : (UniqueFactorizationMonoid.factors (toQ f)).prod ≠ 0 := by
    intro h; rw [h, zero_mul] at hu; exact toQ_ne_zero hf hu.symm
  refine (card_le_totalDegree_prod _ fun x hx =>
    UniqueFactorizationMonoid.irreducible_of_factor x hx).trans ?_
  refine le_trans ?_ (totalDegree_toQ_le f)
  have h := congrArg MvPolynomial.totalDegree hu
  rw [MvPolynomial.totalDegree_mul_of_isDomain hp0 u.ne_zero] at h
  omega

/-! ### The criterion for one factor -/

open Classical in
/-- The `D6Data` attached to `w` by Lemma 2.7 (when `w` is reduced with at most two poles). -/
def d6Of (w : IParam) : D6Data :=
  if h : w.Reduced ∧ w.poleCount ≤ 2 then (exists_valid_of_poleCount h.1 h.2).choose
  else ⟨BQ.zero, BQ.zero, 0, 0, 0, 0, 0, 0⟩

lemma d6Of_valid {w : IParam} (hw : w.Reduced) (hpc : w.poleCount ≤ 2) : (d6Of w).Valid w := by
  rw [d6Of, dif_pos ⟨hw, hpc⟩]
  exact (exists_valid_of_poleCount hw hpc).choose_spec.1

/-- The data `d6Of w` always has the shapes of Lemma 2.7 (trivially when it is the default). -/
lemma d6Of_shape (w : IParam) : (d6Of w).Shape := by
  unfold d6Of
  split_ifs with h
  · exact (exists_valid_of_poleCount h.1 h.2).choose_spec.2
  · exact ⟨fun _ => Or.inl ⟨rfl, rfl, rfl⟩, fun h => absurd rfl h⟩

/-- **Steps D5–D6.** A parametrisation of Poulakis's box with at most two poles passes the check. -/
def ParamZero (g : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∃ w ∈ paramSet g, w.poleCount ≤ 2 ∧ (d6Of w).Check w

/-- The finite criterion for one irreducible factor. -/
def Criterion (g : MvPolynomial (Fin 2) ℤ) : Prop := BoxZero g ∨ SingZero g ∨ ParamZero g

lemma BoxZero.hasIntZero {g : MvPolynomial (Fin 2) ℤ} (h : BoxZero g) : HasIntZero g := by
  obtain ⟨a, -, b, -, h⟩ := h
  exact ⟨a, b, h⟩

lemma ParamZero.hasIntZero {g : MvPolynomial (Fin 2) ℤ} (h : ParamZero g) : HasIntZero g := by
  obtain ⟨w, hw, hpc, hc⟩ := h
  obtain ⟨-, hred, hon, -⟩ := mem_paramSet hw
  exact point_of_intValues hred hon (D6Data.intValues_of_check (d6Of_valid hred hpc) hc)

/-- **Soundness.** -/
lemma Criterion.hasIntZero {g : MvPolynomial (Fin 2) ℤ} (h : Criterion g) : HasIntZero g := by
  rcases h with h | h | h
  exacts [h.hasIntZero, h.hasIntZero, h.hasIntZero]

/-- **Completeness** for one irreducible factor (the case analysis of Part I, §4). -/
theorem criterion_of_zero (H1 : EffectiveMordellSharp.AllDegrees) (H2 : Poulakis)
    (B1 : RiemannGenus) (B2 : PolesArePlaces) (B3 : LiftNonsingular) (B4 : NonsingularAbsIrred)
    {g : MvPolynomial (Fin 2) ℤ} (hg0 : g ≠ 0) (hirr : Irreducible (toQ g)) {a b : ℤ}
    (hab : MvPolynomial.eval ![a, b] g = 0) : Criterion g := by
  by_cases hδ : g.totalDegree ≤ 1
  · exact Or.inl (boxZero_of_totalDegree_le_one hg0 hδ hab)
  by_cases hx : g.degreeOf 0 = 0
  · exact Or.inl (boxZero_of_degreeOf_eq_zero hg0 hx hab)
  by_cases hy : g.degreeOf 1 = 0
  · exact Or.inl (boxZero_of_degreeOf_eq_zero hg0 hy hab)
  have hx1 : 1 ≤ g.degreeOf 0 := by omega
  have hy1 : 1 ≤ g.degreeOf 1 := by omega
  have h0 : MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (toQ g) = 0 := by
    rw [eval_toQ_pair, hab, Int.cast_zero]
  by_cases hns : NonsingularAt g a b
  swap
  · have h1 : MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (MvPolynomial.pderiv 0 (toQ g)) = 0 := by
      by_contra h; exact hns ⟨h0, Or.inl h⟩
    exact Or.inr (Or.inl (singZero_of_singular hirr (by rw [degreeOf_toQ]; exact hx1) hab h1))
  have habs : AbsIrred g := B4 g hirr a b hns
  obtain ⟨gen, n, hT, hn⟩ := B1 g habs hx1 hy1
  by_cases h2 : 2 < 2 * gen + n
  · obtain ⟨ha, hb⟩ := siegel_box H1 g hT h2 hab
    exact Or.inl ⟨a, mem_box ha, b, mem_box hb, hab⟩
  have hgen : gen = 0 := by omega
  have hn2 : n ≤ 2 := by omega
  subst hgen
  obtain ⟨-, Ω, iF, iA, x, y, htr, hadj, hev0, hgenus, hcard⟩ := hT
  have hfd : FFData g Ω x y := ⟨htr, hadj, hev0⟩
  obtain ⟨q, hqd, hqh, -, -, l₁, l₂, hl₁, hl₂, hon, hbir⟩ :=
    H2 g habs (by omega) ⟨Ω, iF, iA, x, y, hfd, hgenus⟩ ⟨a, b, hns⟩
  obtain ⟨w, hw, hred, hon', hbir'⟩ := exists_mem_paramSet g q hqd hqh hl₁ hl₂ hon hbir
  have hpc : w.poleCount ≤ 2 := by
    have := B2 g habs hx1 hy1 w hred hon' hbir' Ω x y hfd
    rw [hcard] at this
    exact (by exact_mod_cast this : w.poleCount ≤ n).trans hn2
  obtain ⟨u, v, huv, hB, hB', hA, hA'⟩ := B3 g habs hx1 hy1 w hred hon' hbir' a b hns
  refine Or.inr (Or.inr ⟨w, hw, hpc, D6Data.check_of_coprime hred (d6Of_valid hred hpc) huv hB hB' ?_ ?_⟩)
  · exact ⟨a, by exact_mod_cast hA.trans (mul_comm _ _)⟩
  · exact ⟨b, by exact_mod_cast hA'.trans (mul_comm _ _)⟩

/-! ### Theorem A -/

/-- **Theorem A** (the equivalence). Under (H1) the effective Mordell–Siegel statement of
Alpöge and collaborator, (H2) Poulakis's Theorem 2.3 and the algebraic-geometry inputs (B1)–(B4),
`f ∈ ℤ[x, y]` has a zero in `ℤ²` iff `f = 0` or one of the integer models `g` of the irreducible
factors of `f` over `ℚ` satisfies the finite criterion of steps D2–D6. -/
theorem smale5 (H1 : EffectiveMordellSharp.AllDegrees) (H2 : Poulakis)
    (B1 : RiemannGenus) (B2 : PolesArePlaces) (B3 : LiftNonsingular) (B4 : NonsingularAbsIrred)
    (f : MvPolynomial (Fin 2) ℤ) :
    HasIntZero f ↔ f = 0 ∨ ∃ g ∈ factorSet f, Criterion g := by
  constructor
  · rintro ⟨a, b, hab⟩
    by_cases hf : f = 0
    · exact Or.inl hf
    obtain ⟨g, hg, hgab⟩ := exists_factor_of_hasIntZero hf hab
    obtain ⟨hg0, hirr⟩ := factorSet_irreducible hg
    exact Or.inr ⟨g, hg, criterion_of_zero H1 H2 B1 B2 B3 B4 hg0 hirr hgab⟩
  · rintro (rfl | ⟨g, hg, hc⟩)
    · exact ⟨0, 0, by simp⟩
    · exact hasIntZero_of_factor hg hc.hasIntZero

/-! ### The decision procedure and the size of the search -/

/-- `ParamZero` with the D6 check in its fully bounded form. -/
def ParamZeroFin (g : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∃ w ∈ paramSet g, w.poleCount ≤ 2 ∧ (d6Of w).CheckFin w

lemma paramZero_iff (g : MvPolynomial (Fin 2) ℤ) : ParamZero g ↔ ParamZeroFin g := by
  unfold ParamZero ParamZeroFin
  simp only [D6Data.check_iff]

/-- The criterion with every quantifier ranging over an explicit `Finset`; the only predicate
that is not a finite evaluation is `BQPred`. -/
def CriterionFin (g : MvPolynomial (Fin 2) ℤ) : Prop := BoxZero g ∨ SingZero g ∨ ParamZeroFin g

/-- **Theorem A, bounded form.** -/
theorem smale5_fin (H1 : EffectiveMordellSharp.AllDegrees) (H2 : Poulakis)
    (B1 : RiemannGenus) (B2 : PolesArePlaces) (B3 : LiftNonsingular) (B4 : NonsingularAbsIrred)
    (f : MvPolynomial (Fin 2) ℤ) :
    HasIntZero f ↔ f.support = ∅ ∨ ∃ g ∈ factorSet f, CriterionFin g := by
  rw [smale5 H1 H2 B1 B2 B3 B4 f, MvPolynomial.support_eq_empty]
  simp only [Criterion, CriterionFin, paramZero_iff]

/-- `ParamZeroFin` with each binary quadratic question decided by `D6Data.sysDec` (Theorem B's
procedure in the irreducible quadratic case). -/
def ParamZeroDec (g : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∃ w ∈ paramSet g, w.poleCount ≤ 2 ∧ (d6Of w).CheckDec w

/-- The criterion in the form that is decided. -/
def CriterionDec (g : MvPolynomial (Fin 2) ℤ) : Prop := BoxZero g ∨ SingZero g ∨ ParamZeroDec g

lemma paramZeroFin_iff_dec (HG : Gauss.GaussCycle) (g : MvPolynomial (Fin 2) ℤ) :
    ParamZeroFin g ↔ ParamZeroDec g := by
  unfold ParamZeroFin ParamZeroDec
  simp only [D6Data.checkFin_iff_dec HG _ (d6Of_shape _)]

/-- **Theorem A, decided form.** The criterion of `smale5_fin` with every binary quadratic question
answered by `D6Data.sysDec`, under Gauss's theorem (G). -/
theorem smale5_dec (H1 : EffectiveMordellSharp.AllDegrees) (H2 : Poulakis) (HG : Gauss.GaussCycle)
    (B1 : RiemannGenus) (B2 : PolesArePlaces) (B3 : LiftNonsingular) (B4 : NonsingularAbsIrred)
    (f : MvPolynomial (Fin 2) ℤ) :
    HasIntZero f ↔ f.support = ∅ ∨ ∃ g ∈ factorSet f, CriterionDec g := by
  rw [smale5_fin H1 H2 B1 B2 B3 B4 f]
  simp only [CriterionFin, CriterionDec, paramZeroFin_iff_dec HG]

section Decide

instance (g : MvPolynomial (Fin 2) ℤ) : Decidable (BoxZero g) := by
  unfold BoxZero; infer_instance

instance (g : MvPolynomial (Fin 2) ℤ) : Decidable (SingZero g) := by
  unfold SingZero; infer_instance

instance (g : MvPolynomial (Fin 2) ℤ) : Decidable (ParamZeroDec g) := by
  unfold ParamZeroDec; infer_instance

instance (g : MvPolynomial (Fin 2) ℤ) : Decidable (CriterionDec g) := by
  unfold CriterionDec; infer_instance

end Decide

/-- **Theorem A, the decision.** Given the hypotheses and Gauss's theorem (G) on the principal
cycle, whether `f` has a zero in `ℤ²` is decided by the finite search of `smale5_dec`: finitely
many evaluations of integer polynomials over explicit `Finset`s and finitely many runs of the
explicit procedures `lin1`, `lin2` and Theorem B's `Gauss.Dec`. -/
def decideHasIntZero (H1 : EffectiveMordellSharp.AllDegrees) (H2 : Poulakis) (HG : Gauss.GaussCycle)
    (B1 : RiemannGenus) (B2 : PolesArePlaces) (B3 : LiftNonsingular) (B4 : NonsingularAbsIrred)
    (f : MvPolynomial (Fin 2) ℤ) : Decidable (HasIntZero f) :=
  decidable_of_iff _ (smale5_dec H1 H2 HG B1 B2 B3 B4 f).symm

/-- The sizes of the finite sets searched. -/
theorem smale5_search_bounds (f g : MvPolynomial (Fin 2) ℤ) (b : ℤ) (w : IParam) (D : D6Data)
    (M : ℤ) :
    (factorSet f).card ≤ f.totalDegree ∧
    (Finset.Icc (-(boxRad g : ℤ)) (boxRad g)).card = 2 * boxRad g + 1 ∧
    (intRoots (singRes g)).card ≤ (singRes g).natDegree ∧
    (intRoots (fibre g b)).card ≤ g.degreeOf 0 ∧
    (paramSet g).card ≤
      ((2 * poulakisHtBound g.totalDegree (ht g)) ^ poulakisDegBound g.totalDegree) ^ 4 ∧
    (Finset.Icc (-D6Data.kBound w D) (D6Data.kBound w D)).card = (2 * D6Data.kBound w D + 1).toNat ∧
    (Finset.Ico 0 |M|).card = M.natAbs := by
  refine ⟨card_factorSet_le f, ?_, card_intRoots_le _, ?_, card_paramSet_le g, ?_, ?_⟩
  · rw [Int.card_Icc]; omega
  · exact (card_intRoots_le _).trans ((natDegree_fibre_le g b).trans (degreeOf_toQ g 0).le)
  · rw [Int.card_Icc]; omega
  · rw [Int.card_Ico, sub_zero, Int.abs_eq_natAbs]; omega

end Smale5
