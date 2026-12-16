/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.D6

/-!
# Lemma 2.7: denominator forms with at most two distinct roots on `ℙ¹(ℚ̄)`

If the denominators `b, b'` of a reduced parametrisation have at most two distinct poles on
`ℙ¹(ℚ̄)` (`poleCount ≤ 2`), they factor as `B = c L₁^{e₁} L₂^{e₂}`, `B' = c' L₁^{e₁'} L₂^{e₂'}` with
integer pole forms of one of the shapes: none; one linear or irreducible quadratic form; two linear
forms. This is the `D6Data` used by step D6.
-/

noncomputable section

open Polynomial UniqueFactorizationMonoid

namespace Smale5

section hevLemmas

variable {R : Type*} [CommRing R]

lemma hev_sum {ι : Type*} (s : Finset ι) (p : ι → R[X]) (m : ℕ) (u v : R) :
    hev (∑ i ∈ s, p i) m u v = ∑ i ∈ s, hev (p i) m u v := by
  simp [hev, map_sum]

lemma hev_eq_sum (p : R[X]) {n : ℕ} (hn : p.natDegree ≤ n) (u v : R) :
    hev p n u v = ∑ i ∈ Finset.range (n + 1), p.coeff i * u ^ i * v ^ (n - i) := by
  conv_lhs => rw [p.as_sum_range' (n + 1) (Nat.lt_succ_of_le hn)]
  rw [hev_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hev_monomial, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

lemma hev_one_deg (m : ℕ) (u v : R) : hev (1 : R[X]) m u v = v ^ m := by
  simpa using hev_C (1 : R) m u v

lemma hev_multiset_prod (S : Multiset R[X]) (u v : R) :
    hev S.prod (S.map natDegree).sum u v = (S.map fun p => hev p p.natDegree u v).prod := by
  induction S using Multiset.induction_on with
  | empty => simp [hev_one_deg]
  | cons p S ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      hev_mul _ _ le_rfl (natDegree_multiset_prod_le S), ih, Multiset.map_cons, Multiset.prod_cons]

/-- Lowering the formal degree to the actual degree costs a power of `v`. -/
lemma hev_deg_shift (p : R[X]) {m : ℕ} (hm : p.natDegree ≤ m) (u v : R) :
    hev p m u v = hev p p.natDegree u v * v ^ (m - p.natDegree) := by
  have := hev_mul p 1 (le_refl p.natDegree) (by simp : (1 : R[X]).natDegree ≤ m - p.natDegree) u v
  rw [mul_one, Nat.add_sub_cancel' hm, hev_one_deg] at this
  exact this

end hevLemmas

/-! ### Integer forms from rational polynomials of degree `1` or `2` -/

/-- A common denominator of the coefficients of degree `≤ 2`. -/
def scal (q : ℚ[X]) : ℚ := ((q.coeff 0).den * (q.coeff 1).den * (q.coeff 2).den : ℕ)

/-- Integer coefficient of `scal q · q` in degree `0`. -/
def ic0 (q : ℚ[X]) : ℤ := (q.coeff 0).num * (q.coeff 1).den * (q.coeff 2).den
/-- Integer coefficient of `scal q · q` in degree `1`. -/
def ic1 (q : ℚ[X]) : ℤ := (q.coeff 1).num * (q.coeff 0).den * (q.coeff 2).den
/-- Integer coefficient of `scal q · q` in degree `2`. -/
def ic2 (q : ℚ[X]) : ℤ := (q.coeff 2).num * (q.coeff 0).den * (q.coeff 1).den

lemma scal_ne_zero (q : ℚ[X]) : scal q ≠ 0 := by
  unfold scal; positivity

lemma ic0_eq (q : ℚ[X]) : (ic0 q : ℚ) = scal q * q.coeff 0 := by
  unfold ic0 scal; push_cast; rw [← Rat.mul_den_eq_num (q.coeff 0)]; ring

lemma ic1_eq (q : ℚ[X]) : (ic1 q : ℚ) = scal q * q.coeff 1 := by
  unfold ic1 scal; push_cast; rw [← Rat.mul_den_eq_num (q.coeff 1)]; ring

lemma ic2_eq (q : ℚ[X]) : (ic2 q : ℚ) = scal q * q.coeff 2 := by
  unfold ic2 scal; push_cast; rw [← Rat.mul_den_eq_num (q.coeff 2)]; ring

/-- The integer binary form `scal q · q(u, v)` of a polynomial `q` of degree `1` or `2`. -/
def formOf (q : ℚ[X]) : BQ :=
  if q.natDegree ≤ 1 then ⟨0, 0, 0, ic1 q, ic0 q, 0⟩ else ⟨ic2 q, ic1 q, ic0 q, 0, 0, 0⟩

lemma formOf_eval {q : ℚ[X]} (h1 : 1 ≤ q.natDegree) (h2 : q.natDegree ≤ 2) (u v : ℤ) :
    ((formOf q).eval u v : ℚ) = scal q * hev q q.natDegree (u : ℚ) (v : ℚ) := by
  rw [hev_eq_sum q le_rfl]
  unfold formOf
  split_ifs with h
  · have hd : q.natDegree = 1 := by omega
    rw [hd]
    simp only [BQ.eval, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    rw [ic0_eq, ic1_eq]; ring
  · have hd : q.natDegree = 2 := by omega
    rw [hd]
    simp only [BQ.eval, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    rw [ic0_eq, ic1_eq, ic2_eq]; ring

lemma formOf_linear {q : ℚ[X]} (h : q.natDegree ≤ 1) : (formOf q).IsLinear := by
  unfold formOf; rw [if_pos h]; exact ⟨rfl, rfl, rfl⟩

/-- The form of an irreducible quadratic over `ℚ` has non-square discriminant. -/
lemma formOf_nonsplit {q : ℚ[X]} (hirr : Irreducible q) (h2 : q.natDegree = 2) :
    (formOf q).IsNonsplit := by
  unfold formOf; rw [if_neg (by omega)]
  refine ⟨rfl, rfl, rfl, fun r hr => ?_⟩
  simp only at hr
  have hc2 : q.coeff 2 ≠ 0 := by
    rw [← h2, coeff_natDegree]; exact leadingCoeff_ne_zero.2 hirr.ne_zero
  have hs := scal_ne_zero q
  have e : (r : ℚ) * r = scal q ^ 2 * (q.coeff 1 ^ 2 - 4 * q.coeff 2 * q.coeff 0) := by
    have := congrArg (Int.cast : ℤ → ℚ) hr
    push_cast at this
    rw [ic0_eq, ic1_eq, ic2_eq] at this
    linear_combination this
  set ρ : ℚ := r / scal q
  have hρ : ρ ^ 2 = q.coeff 1 ^ 2 - 4 * q.coeff 2 * q.coeff 0 := by
    simp only [ρ]; rw [div_pow, div_eq_iff (pow_ne_zero 2 hs)]; linear_combination e
  set x : ℚ := (ρ - q.coeff 1) / (2 * q.coeff 2)
  have hx : 2 * q.coeff 2 * x = ρ - q.coeff 1 := by
    simp only [x]; field_simp
  have hev : q.eval x = q.coeff 2 * x ^ 2 + q.coeff 1 * x + q.coeff 0 := by
    rw [eval_eq_sum_range, h2]; simp [Finset.sum_range_succ]; ring
  have h4 : 4 * q.coeff 2 * q.eval x = 0 := by
    rw [hev]; linear_combination (2 * q.coeff 2 * x + ρ + q.coeff 1) * hx + hρ
  have hroot : q.IsRoot x := by
    have : (4 * q.coeff 2) ≠ 0 := mul_ne_zero (by norm_num) hc2
    exact (mul_eq_zero.1 h4).resolve_left this
  have := degree_eq_one_of_irreducible_of_root hirr hroot
  rw [degree_eq_natDegree hirr.ne_zero, h2] at this
  exact absurd this (by decide)

/-- The linear form `v` (the pole `T = ∞`). -/
def vForm : BQ := ⟨0, 0, 0, 0, 1, 0⟩

lemma vForm_eval (u v : ℤ) : vForm.eval u v = v := by simp [vForm, BQ.eval]

lemma vForm_linear : vForm.IsLinear := ⟨rfl, rfl, rfl⟩

/-! ### From a list of at most two pole forms to `D6Data` -/

/-- A pole form with its exponents in `B` and `B'` and the scaling `d` (the factor of `B` is
`(L/d)^e`). -/
structure PoleForm where
  L : BQ
  e : ℕ
  e' : ℕ
  d : ℚ

/-- The product `∏ (L(u,v)/d)^e` over a list of pole forms. -/
def lprod (Fs : List PoleForm) (sel : PoleForm → ℕ) (u v : ℤ) : ℚ :=
  (Fs.map fun F => ((F.L.eval u v : ℚ) / F.d) ^ sel F).prod

lemma exists_valid_of_list (w : IParam) (Fs : List PoleForm) (lc lc' : ℚ) (hlc : lc ≠ 0)
    (hlc' : lc' ≠ 0) (hd : ∀ F ∈ Fs, F.d ≠ 0)
    (hB : ∀ u v : ℤ, ((hev w.b w.m u v : ℤ) : ℚ) = lc * lprod Fs PoleForm.e u v)
    (hB' : ∀ u v : ℤ, ((hev w.b' w.m' u v : ℤ) : ℚ) = lc' * lprod Fs PoleForm.e' u v)
    (hlen : Fs.length ≤ 2) (hlin : Fs.length = 2 → ∀ F ∈ Fs, F.L.IsLinear)
    (huse : ∀ F ∈ Fs, 1 ≤ F.e + F.e') (hsh : ∀ F ∈ Fs, F.L.IsLinear ∨ F.L.IsNonsplit) :
    ∃ D : D6Data, D.Valid w ∧ D.Shape := by
  match Fs, hlen with
  | [], _ =>
    refine ⟨⟨BQ.zero, BQ.zero, 0, 0, 0, 0, lc, lc'⟩, ⟨hlc, hlc', ?_, ?_, Or.inl rfl⟩,
      fun _ => Or.inl ⟨rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
    · intro u v; simpa [lprod] using hB u v
    · intro u v; simpa [lprod] using hB' u v
  | [F], _ =>
    have hF : F.d ≠ 0 := hd F (by simp)
    refine ⟨⟨F.L, BQ.zero, F.e, 0, F.e', 0, lc / F.d ^ F.e, lc' / F.d ^ F.e'⟩,
      ⟨div_ne_zero hlc (pow_ne_zero _ hF), div_ne_zero hlc' (pow_ne_zero _ hF), ?_, ?_, Or.inl rfl⟩,
      fun _ => hsh F (by simp), fun h => absurd rfl h⟩
    · intro u v; rw [hB u v]; simp [lprod, div_pow]; ring
    · intro u v; rw [hB' u v]; simp [lprod, div_pow]; ring
  | [F, G], _ =>
    have hF : F.d ≠ 0 := hd F (by simp)
    have hG : G.d ≠ 0 := hd G (by simp)
    refine ⟨⟨F.L, G.L, F.e, G.e, F.e', G.e', lc / (F.d ^ F.e * G.d ^ G.e),
      lc' / (F.d ^ F.e' * G.d ^ G.e')⟩, ⟨div_ne_zero hlc (by positivity),
      div_ne_zero hlc' (by positivity), ?_, ?_,
      Or.inr ⟨hlin rfl F (by simp), hlin rfl G (by simp), huse F (by simp)⟩⟩,
      fun _ => Or.inl (hlin rfl F (by simp)), fun _ => ⟨hlin rfl F (by simp), hlin rfl G (by simp)⟩⟩
    · intro u v; rw [hB u v]; simp [lprod, div_pow]; field_simp
    · intro u v; rw [hB' u v]; simp [lprod, div_pow]; field_simp

/-! ### Counting the distinct roots through the irreducible factors over `ℚ` -/

lemma card_roots_irreducible {p : ℚ[X]} (hp : Irreducible p) :
    (p.map (algebraMap ℚ Qbar)).roots.toFinset.card = p.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hp.separable.map),
    IsAlgClosed.card_roots_eq_natDegree, natDegree_map]

lemma sum_natDegree_le_card_roots (F : ℚ[X]) (hF : F ≠ 0) :
    ∑ p ∈ (normalizedFactors F).toFinset, p.natDegree ≤
      (F.map (algebraMap ℚ Qbar)).roots.toFinset.card := by
  classical
  set PP := (normalizedFactors F).toFinset
  set R : ℚ[X] → Finset Qbar := fun p => (p.map (algebraMap ℚ Qbar)).roots.toFinset
  have hirr : ∀ p ∈ PP, Irreducible p := fun p hp =>
    irreducible_of_normalized_factor p (Multiset.mem_toFinset.1 hp)
  have hmonic : ∀ p ∈ PP, p.Monic := fun p hp => by
    have h := normalize_normalized_factor p (Multiset.mem_toFinset.1 hp)
    rw [← h]; exact monic_normalize (hirr p hp).ne_zero
  have hsum : ∑ p ∈ PP, p.natDegree = ∑ p ∈ PP, (R p).card :=
    Finset.sum_congr rfl fun p hp => (card_roots_irreducible (hirr p hp)).symm
  rw [hsum, ← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro r hr
    obtain ⟨p, hp, hr⟩ := Finset.mem_biUnion.1 hr
    have hdvd : p ∣ F := dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.1 hp)
    have hpm : p.map (algebraMap ℚ Qbar) ≠ 0 := (Polynomial.map_ne_zero (hirr p hp).ne_zero)
    rw [Multiset.mem_toFinset, mem_roots hpm] at hr
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hF)]
    exact hr.dvd (Polynomial.map_dvd _ hdvd)
  · intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro r hrp hrq
    apply hpq
    have hpm : p.map (algebraMap ℚ Qbar) ≠ 0 := Polynomial.map_ne_zero (hirr p hp).ne_zero
    have hqm : q.map (algebraMap ℚ Qbar) ≠ 0 := Polynomial.map_ne_zero (hirr q hq).ne_zero
    simp only [R, Multiset.mem_toFinset, mem_roots hpm, mem_roots hqm, IsRoot.def,
      eval_map_algebraMap] at hrp hrq
    rw [minpoly.eq_of_irreducible_of_monic (hirr p hp) hrp (hmonic p hp),
      minpoly.eq_of_irreducible_of_monic (hirr q hq) hrq (hmonic q hq)]

/-! ### Lemma 2.7 -/

lemma map_int_qbar (b : ℤ[X]) :
    b.map (Int.castRingHom Qbar) = (b.map (Int.castRingHom ℚ)).map (algebraMap ℚ Qbar) := by
  rw [Polynomial.map_map]; congr 1

lemma hev_cast (p : ℤ[X]) (m : ℕ) (u v : ℤ) :
    ((hev p m u v : ℤ) : ℚ) = hev (p.map (Int.castRingHom ℚ)) m (u : ℚ) (v : ℚ) := by
  simpa using (hev_map (Int.castRingHom ℚ) p m u v).symm

/-- The value of a nonzero polynomial over `ℚ` as a product over its irreducible factors. -/
lemma hev_factor_formula (β : ℚ[X]) (hβ : β ≠ 0) (PP : Finset ℚ[X])
    (hPP : (normalizedFactors β).toFinset ⊆ PP) (x y : ℚ) :
    hev β β.natDegree x y = β.leadingCoeff *
      ∏ p ∈ PP, hev p p.natDegree x y ^ (normalizedFactors β).count p := by
  classical
  set S := normalizedFactors β
  have hmon : ∀ p ∈ S, p.Monic := fun p hp => by
    rw [← normalize_normalized_factor p hp]
    exact monic_normalize (irreducible_of_normalized_factor p hp).ne_zero
  have hdeg : β.natDegree = (S.map natDegree).sum := by
    conv_lhs => rw [← leadingCoeff_mul_prod_normalizedFactors β]
    rw [natDegree_C_mul (leadingCoeff_ne_zero.2 hβ), natDegree_multiset_prod_of_monic _ hmon]
  have hβeq : β = C β.leadingCoeff * S.prod := (leadingCoeff_mul_prod_normalizedFactors β).symm
  have e : hev β β.natDegree x y = hev (C β.leadingCoeff * S.prod) (S.map natDegree).sum x y := by
    rw [← hdeg]; conv_lhs => arg 1; rw [hβeq]
  rw [e, hev_C_mul, hev_multiset_prod, Finset.prod_multiset_map_count]
  congr 1
  refine Finset.prod_subset hPP fun p _ hp => ?_
  rw [Multiset.count_eq_zero.2 (fun h => hp (Multiset.mem_toFinset.2 h)), pow_zero]

/-- **Lemma 2.7.** A reduced parametrisation with at most two poles on `ℙ¹(ℚ̄)` has valid
`D6Data`. -/
theorem exists_valid_of_poleCount {w : IParam} (hw : w.Reduced) (hpc : w.poleCount ≤ 2) :
    ∃ D : D6Data, D.Valid w ∧ D.Shape := by
  classical
  obtain ⟨⟨-, hbm, -, hb0, -⟩, ⟨-, hbm', -, hb0', -⟩⟩ := hw
  set φ := Int.castRingHom ℚ
  have hinj : Function.Injective φ := RingHom.injective_int φ
  set β := w.b.map φ
  set β' := w.b'.map φ
  have hβ : β ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hb0
  have hβ' : β' ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hb0'
  have hnd : β.natDegree = w.b.natDegree := natDegree_map_eq_of_injective hinj _
  have hnd' : β'.natDegree = w.b'.natDegree := natDegree_map_eq_of_injective hinj _
  set S := normalizedFactors β
  set S' := normalizedFactors β'
  set PP := (normalizedFactors (β * β')).toFinset
  have hSS : normalizedFactors (β * β') = S + S' := normalizedFactors_mul hβ hβ'
  have hSPP : S.toFinset ⊆ PP := by
    intro p hp; simp only [PP, hSS, Multiset.toFinset_add, Finset.mem_union]; exact Or.inl hp
  have hSPP' : S'.toFinset ⊆ PP := by
    intro p hp; simp only [PP, hSS, Multiset.toFinset_add, Finset.mem_union]; exact Or.inr hp
  have hirr : ∀ p ∈ PP, Irreducible p := fun p hp =>
    irreducible_of_normalized_factor p (Multiset.mem_toFinset.1 hp)
  -- the pole at infinity
  set s := w.m - w.b.natDegree
  set s' := w.m' - w.b'.natDegree
  have hninf : ¬ (w.b.coeff w.m = 0 ∨ w.b'.coeff w.m' = 0) → s = 0 ∧ s' = 0 := by
    intro h
    rw [not_or] at h
    have h1 : w.m ≤ w.b.natDegree := le_natDegree_of_ne_zero h.1
    have h2 : w.m' ≤ w.b'.natDegree := le_natDegree_of_ne_zero h.2
    omega
  have hinf : (w.b.coeff w.m = 0 ∨ w.b'.coeff w.m' = 0) → 1 ≤ s + s' := by
    rintro (h | h)
    · have : w.b.natDegree ≠ w.m := fun e => by
        rw [← e] at h; exact hb0 (leadingCoeff_eq_zero.1 h)
      omega
    · have : w.b'.natDegree ≠ w.m' := fun e => by
        rw [← e] at h; exact hb0' (leadingCoeff_eq_zero.1 h)
      omega
  -- counting
  have hcount : ∑ p ∈ PP, p.natDegree +
      (if w.b.coeff w.m = 0 ∨ w.b'.coeff w.m' = 0 then 1 else 0) ≤ 2 := by
    have h1 : ∑ p ∈ PP, p.natDegree ≤ ((β * β').map (algebraMap ℚ Qbar)).roots.toFinset.card :=
      sum_natDegree_le_card_roots (β * β') (mul_ne_zero hβ hβ')
    have h2 : ((w.b * w.b').map (Int.castRingHom Qbar)) = (β * β').map (algebraMap ℚ Qbar) := by
      rw [map_int_qbar, Polynomial.map_mul]
    have h3 := hpc
    unfold IParam.poleCount at h3
    rw [h2] at h3
    omega
  have hdeg1 : ∀ p ∈ PP, 1 ≤ p.natDegree := fun p hp =>
    Nat.one_le_iff_ne_zero.2 fun h => (hirr p hp).not_isUnit
      (isUnit_iff_degree_eq_zero.2 (by
        rw [degree_eq_natDegree (hirr p hp).ne_zero, h]; rfl))
  have hcard : ∀ p ∈ PP, p.natDegree + (PP.card - 1) ≤ ∑ q ∈ PP, q.natDegree := by
    intro p hp
    rw [← Finset.add_sum_erase _ _ hp, ← Finset.card_erase_of_mem hp]
    have : (PP.erase p).card ≤ ∑ q ∈ PP.erase p, q.natDegree := by
      simpa using Finset.card_nsmul_le_sum (PP.erase p) natDegree 1
        (fun q hq => hdeg1 q (Finset.mem_of_mem_erase hq))
    omega
  -- the list of pole forms
  set Fp : List PoleForm := PP.toList.map fun p => ⟨formOf p, S.count p, S'.count p, scal p⟩
  set Fi : List PoleForm :=
    if w.b.coeff w.m = 0 ∨ w.b'.coeff w.m' = 0 then [⟨vForm, s, s', 1⟩] else []
  have hlenFi : Fi.length = if w.b.coeff w.m = 0 ∨ w.b'.coeff w.m' = 0 then 1 else 0 := by
    simp only [Fi]; split_ifs <;> rfl
  refine exists_valid_of_list w (Fp ++ Fi) β.leadingCoeff β'.leadingCoeff
    (leadingCoeff_ne_zero.2 hβ) (leadingCoeff_ne_zero.2 hβ') ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro F hF
    simp only [Fp, Fi, List.mem_append, List.mem_map, Finset.mem_toList] at hF
    rcases hF with ⟨p, -, rfl⟩ | hF
    · exact scal_ne_zero p
    · split_ifs at hF
      · simp at hF; rw [hF]; norm_num
      · simp at hF
  · intro u v
    have hform : ∀ p ∈ PP, ((formOf p).eval u v : ℚ) / scal p = hev p p.natDegree (u : ℚ) (v : ℚ) :=
      fun p hp => by
        have h2 : p.natDegree ≤ 2 := by
          have := Finset.single_le_sum (f := natDegree) (fun q _ => Nat.zero_le _) hp
          omega
        rw [formOf_eval (hdeg1 p hp) h2 u v, mul_div_cancel_left₀ _ (scal_ne_zero p)]
    have hFp : (Fp.map fun F => ((F.L.eval u v : ℚ) / F.d) ^ F.e).prod =
        ∏ p ∈ PP, hev p p.natDegree (u : ℚ) (v : ℚ) ^ S.count p := by
      simp only [Fp, List.map_map, Function.comp_def]
      rw [Finset.prod_map_toList]
      exact Finset.prod_congr rfl fun p hp => by rw [hform p hp]
    have hFi : (Fi.map fun F => ((F.L.eval u v : ℚ) / F.d) ^ F.e).prod = (v : ℚ) ^ s := by
      simp only [Fi]
      split_ifs with h
      · simp [vForm_eval]
      · simp [(hninf h).1]
    unfold lprod
    rw [List.map_append, List.prod_append, hFp, hFi, hev_cast,
      hev_deg_shift _ ((natDegree_map_le).trans hbm), hev_factor_formula β hβ PP hSPP]
    simp only [s, S, natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ))]
    ring
  · intro u v
    have hform : ∀ p ∈ PP, ((formOf p).eval u v : ℚ) / scal p = hev p p.natDegree (u : ℚ) (v : ℚ) :=
      fun p hp => by
        have h2 : p.natDegree ≤ 2 := by
          have := Finset.single_le_sum (f := natDegree) (fun q _ => Nat.zero_le _) hp
          omega
        rw [formOf_eval (hdeg1 p hp) h2 u v, mul_div_cancel_left₀ _ (scal_ne_zero p)]
    have hFp : (Fp.map fun F => ((F.L.eval u v : ℚ) / F.d) ^ F.e').prod =
        ∏ p ∈ PP, hev p p.natDegree (u : ℚ) (v : ℚ) ^ S'.count p := by
      simp only [Fp, List.map_map, Function.comp_def]
      rw [Finset.prod_map_toList]
      exact Finset.prod_congr rfl fun p hp => by rw [hform p hp]
    have hFi : (Fi.map fun F => ((F.L.eval u v : ℚ) / F.d) ^ F.e').prod = (v : ℚ) ^ s' := by
      simp only [Fi]
      split_ifs with h
      · simp [vForm_eval]
      · simp [(hninf h).2]
    unfold lprod
    rw [List.map_append, List.prod_append, hFp, hFi, hev_cast,
      hev_deg_shift _ ((natDegree_map_le).trans hbm'), hev_factor_formula β' hβ' PP hSPP']
    simp only [s', S', natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ))]
    ring
  · simp only [List.length_append, Fp, List.length_map, Finset.length_toList, hlenFi]
    have : PP.card ≤ ∑ q ∈ PP, q.natDegree := by
      simpa using Finset.card_nsmul_le_sum PP natDegree 1 hdeg1
    omega
  · intro hlen F hF
    simp only [List.length_append, Fp, List.length_map, Finset.length_toList, hlenFi] at hlen
    simp only [Fp, Fi, List.mem_append, List.mem_map, Finset.mem_toList] at hF
    rcases hF with ⟨p, hp, rfl⟩ | hF
    · apply formOf_linear
      have := hcard p hp
      split_ifs at hcount hlen <;> omega
    · split_ifs at hF
      · simp at hF; rw [hF]; exact vForm_linear
      · simp at hF
  · intro F hF
    simp only [Fp, Fi, List.mem_append, List.mem_map, Finset.mem_toList] at hF
    rcases hF with ⟨p, hp, rfl⟩ | hF
    · have : 0 < (normalizedFactors (β * β')).count p :=
        Multiset.count_pos.2 (Multiset.mem_toFinset.1 hp)
      rw [hSS, Multiset.count_add] at this
      show 1 ≤ S.count p + S'.count p
      omega
    · split_ifs at hF with h
      · simp at hF; rw [hF]; exact hinf h
      · simp at hF
  · intro F hF
    simp only [Fp, Fi, List.mem_append, List.mem_map, Finset.mem_toList] at hF
    rcases hF with ⟨p, hp, rfl⟩ | hF
    · have h2 : p.natDegree ≤ 2 := by
        have := Finset.single_le_sum (f := natDegree) (fun q _ => Nat.zero_le _) hp
        split_ifs at hcount <;> omega
      by_cases h1 : p.natDegree ≤ 1
      · exact Or.inl (formOf_linear h1)
      · exact Or.inr (formOf_nonsplit (hirr p hp) (by omega))
    · split_ifs at hF
      · simp at hF; rw [hF]; exact Or.inl vForm_linear
      · simp at hF

end Smale5
