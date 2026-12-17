module
public import Proofs.residue_valuation_independence

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.residue_map_valuation_subring
open MvPolynomial
open scoped NNReal

variable {Φ : Type} [Field Φ]

private theorem residue_map_eq_residue_class (w : Valuation Φ ℝ≥0) {x : Φ} (hx : w x ≤ 1) :
    residue_map_dual_number_valuation w x = IsLocalRing.residue w.valuationSubring ⟨x, (w.mem_valuationSubring_iff x).2 hx⟩ :=
  dif_pos hx

private theorem valuation_trunc_eq_zero_iff_strict_lt (w : Valuation Φ ℝ≥0) {x : Φ} (hx : w x ≤ 1) :
    residue_map_dual_number_valuation w x = 0 ↔ w x < 1 := by
  rw [residue_map_eq_residue_class w hx, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one]

private theorem valuation_residue_zero (w : Valuation Φ ℝ≥0) : residue_map_dual_number_valuation w 0 = 0 :=
  (valuation_trunc_eq_zero_iff_strict_lt w (by simp)).2 (by simp)

private theorem valuation_residue_one (w : Valuation Φ ℝ≥0) : residue_map_dual_number_valuation w 1 = 1 := by
  rw [residue_map_eq_residue_class w (by simp)]
  exact map_one _

private theorem extend_val_additive (w : Valuation Φ ℝ≥0) {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    residue_map_dual_number_valuation w (x + y) = residue_map_dual_number_valuation w x + residue_map_dual_number_valuation w y := by
  rw [residue_map_eq_residue_class w ((w.map_add x y).trans (max_le hx hy)), residue_map_eq_residue_class w hx, residue_map_eq_residue_class w hy,
    ← map_add (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem residue_mul_residue_subalgebra (w : Valuation Φ ℝ≥0) {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    residue_map_dual_number_valuation w (x * y) = residue_map_dual_number_valuation w x * residue_map_dual_number_valuation w y := by
  rw [residue_map_eq_residue_class w ((map_mul w x y).trans_le (mul_le_one' hx hy)), residue_map_eq_residue_class w hx, residue_map_eq_residue_class w hy,
    ← map_mul (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem valuation_neg_map_eq_neg (w : Valuation Φ ℝ≥0) {x : Φ} (hx : w x ≤ 1) :
    residue_map_dual_number_valuation w (-x) = -residue_map_dual_number_valuation w x := by
  rw [residue_map_eq_residue_class w ((Valuation.map_neg w x).trans_le hx), residue_map_eq_residue_class w hx, ← map_neg (IsLocalRing.residue w.valuationSubring)]
  rfl

private def apply_add_hom_to_coeffs {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R → S) (Q : MvPolynomial σ R) :
    MvPolynomial σ S :=
  ∑ d ∈ Q.support, monomial d (f (Q.coeff d))

private theorem map_coeff_apply {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R → S) (hf : f 0 = 0)
    (Q : MvPolynomial σ R) (d : σ →₀ ℕ) : (apply_add_hom_to_coeffs f Q).coeff d = f (Q.coeff d) := by
  classical
  rw [apply_add_hom_to_coeffs, coeff_sum]
  simp only [coeff_monomial]
  first | rw [Finset.sum_ite_eq'] | rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, hf]

private theorem aeval_expansion_residue_map_valuation_subring_2 {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A] (x : σ → A)
    (P : MvPolynomial σ R) {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    aeval x P = ∑ d ∈ s, algebraMap R A (P.coeff d) * ∏ i ∈ d.support, x i ^ d i := by
  rw [aeval_def, eval₂_eq]
  refine Finset.sum_subset hs fun d _ hd => ?_
  rw [notMem_support_iff.1 hd, map_zero, zero_mul]

variable (E : Type) [Field E] [Algebra E Φ]

private theorem residue_of_integral_element (w : Valuation Φ ℝ≥0) (c : E) :
    residue_map_dual_number_valuation w (algebraMap E Φ c) ∈ residue_subfield_closure w (Set.range (algebraMap E Φ)) := by
  by_cases h : w (algebraMap E Φ c) ≤ 1
  · exact Subfield.subset_closure ⟨algebraMap E Φ c, ⟨⟨c, rfl⟩, h⟩, rfl⟩
  · rw [residue_map_dual_number_valuation, dif_neg h]
    exact zero_mem _

private def residue_map_of_element (w : Valuation Φ ℝ≥0) (c : E) : residue_subfield_closure w (Set.range (algebraMap E Φ)) :=
  ⟨residue_map_dual_number_valuation w (algebraMap E Φ c), residue_of_integral_element E w c⟩

private theorem residue_map_zero_residue_map_valuation_subring_2_3 (w : Valuation Φ ℝ≥0) : residue_map_of_element E w 0 = 0 :=
  Subtype.ext (show residue_map_dual_number_valuation w (algebraMap E Φ 0) = 0 by rw [map_zero, valuation_residue_zero])

private def residue_field_subfield_residue_map_valuation_subring_2 (w : Valuation Φ ℝ≥0) : Subfield (IsLocalRing.ResidueField w.valuationSubring) where
  carrier := {q | ∃ e : E, w (algebraMap E Φ e) ≤ 1 ∧ residue_map_dual_number_valuation w (algebraMap E Φ e) = q}
  mul_mem' := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    exact ⟨e * f, by rw [map_mul, map_mul]; exact mul_le_one' he hf, by rw [map_mul, residue_mul_residue_subalgebra w he hf]⟩
  one_mem' := ⟨1, by simp, by rw [map_one, valuation_residue_one]⟩
  add_mem' := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    exact ⟨e + f, by rw [map_add]; exact (w.map_add _ _).trans (max_le he hf),
      by rw [map_add, extend_val_additive w he hf]⟩
  zero_mem' := ⟨0, by simp, by rw [map_zero, valuation_residue_zero]⟩
  neg_mem' := by
    rintro _ ⟨e, he, rfl⟩
    exact ⟨-e, by rw [map_neg, Valuation.map_neg]; exact he, by rw [map_neg, valuation_neg_map_eq_neg w he]⟩
  inv_mem' := by
    rintro _ ⟨e, he, rfl⟩
    by_cases h0 : residue_map_dual_number_valuation w (algebraMap E Φ e) = 0
    · rw [h0, inv_zero]
      exact ⟨0, by simp, by rw [map_zero, valuation_residue_zero]⟩
    have h1 : w (algebraMap E Φ e) = 1 :=
      le_antisymm he (not_lt.1 fun h => h0 ((valuation_trunc_eq_zero_iff_strict_lt w he).2 h))
    have kernel_nonzero : algebraMap E Φ e ≠ 0 := fun h => by simp [h] at h1
    have hi : w (algebraMap E Φ e⁻¹) = 1 := by rw [map_inv₀, map_inv₀, h1, inv_one]
    refine ⟨e⁻¹, hi.le, eq_inv_of_mul_eq_one_left ?_⟩
    rw [← residue_mul_residue_subalgebra w hi.le he, map_inv₀, inv_mul_cancel₀ kernel_nonzero, valuation_residue_one]

private theorem residue_mem_iff_exists (w : Valuation Φ ℝ≥0) {q : IsLocalRing.ResidueField w.valuationSubring}
    (hq : q ∈ residue_subfield_closure w (Set.range (algebraMap E Φ))) :
    ∃ e : E, w (algebraMap E Φ e) ≤ 1 ∧ residue_map_dual_number_valuation w (algebraMap E Φ e) = q := by
  refine (Subfield.closure_le.2 ?_ : residue_subfield_closure w (Set.range (algebraMap E Φ)) ≤ residue_field_subfield_residue_map_valuation_subring_2 E w) hq
  rintro _ ⟨x, ⟨⟨e, rfl⟩, hx⟩, rfl⟩
  exact ⟨e, hx, rfl⟩

variable {E}

private theorem aeval_residue_commute (w : Valuation Φ ℝ≥0) {g : ℕ} (t : Fin g → Φ) (ht : ∀ j, w (t j) ≤ 1)
    (P : MvPolynomial (Fin g) E) (hP : ∀ d, w (algebraMap E Φ (P.coeff d)) ≤ 1) :
    w (aeval t P) ≤ 1 ∧ residue_map_dual_number_valuation w (aeval t P) = aeval (residue_map_dual_number_valuation w ∘ t) (apply_add_hom_to_coeffs (residue_map_of_element E w) P) := by
  have hm : ∀ x, w x ≤ 1 → x ∈ w.valuationSubring := fun x hx => (w.mem_valuationSubring_iff x).2 hx
  obtain ⟨y, h_y_def_2⟩ : ∃ y : w.valuationSubring, y = ∑ d ∈ P.support,
      (⟨algebraMap E Φ (P.coeff d), hm _ (hP d)⟩ : w.valuationSubring) *
        ∏ i ∈ d.support, (⟨t i, hm _ (ht i)⟩ : w.valuationSubring) ^ d i := ⟨_, rfl⟩
  have hy : (y : Φ) = aeval t P := by
    rw [aeval_expansion_residue_map_valuation_subring_2 t P subset_rfl, h_y_def_2]
    change w.valuationSubring.subtype _ = _
    simp only [map_sum, map_mul, map_prod, map_pow]
    rfl
  have hle : w (aeval t P) ≤ 1 := hy ▸ (w.mem_valuationSubring_iff _).1 y.2
  refine ⟨hle, ?_⟩
  calc residue_map_dual_number_valuation w (aeval t P) = IsLocalRing.residue w.valuationSubring y := by
        rw [residue_map_eq_residue_class w hle]
        exact congrArg _ (Subtype.ext hy.symm)
    _ = aeval (residue_map_dual_number_valuation w ∘ t) (apply_add_hom_to_coeffs (residue_map_of_element E w) P) := by
        rw [aeval_expansion_residue_map_valuation_subring_2 _ _ (s := P.support) ?_, h_y_def_2]
        · simp only [map_sum, map_mul, map_prod, map_pow]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [map_coeff_apply _ (residue_map_zero_residue_map_valuation_subring_2_3 E w)]
          congr 1
          · change _ = residue_map_dual_number_valuation w (algebraMap E Φ (P.coeff d))
            rw [residue_map_eq_residue_class w (hP d)]
          · refine Finset.prod_congr rfl fun i _ => ?_
            rw [Function.comp_apply, residue_map_eq_residue_class w (ht i)]
        · intro d hd
          rw [mem_support_iff, map_coeff_apply _ (residue_map_zero_residue_map_valuation_subring_2_3 E w)] at hd
          rw [mem_support_iff]
          intro h
          exact hd (by rw [h, residue_map_zero_residue_map_valuation_subring_2_3])

private theorem dual_independent_implies_algebraic_independent (w : Valuation Φ ℝ≥0) {g : ℕ} (t : Fin g → Φ) (ht : ∀ j, w (t j) ≤ 1)
    (hG : Dual.valuation_subring_condition_Frame (w.comap (algebraMap E Φ)) w t) :
    AlgebraicIndependent (residue_subfield_closure w (Set.range (algebraMap E Φ))) (residue_map_dual_number_valuation w ∘ t) := by
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra kernel_nonzero
  have hex : ∀ q : residue_subfield_closure w (Set.range (algebraMap E Φ)),
      ∃ e : E, w (algebraMap E Φ e) ≤ 1 ∧ residue_map_of_element E w e = q ∧ (q = 0 → e = 0) := by
    intro q
    by_cases h : q = 0
    · exact ⟨0, by simp, by rw [h, residue_map_zero_residue_map_valuation_subring_2_3], fun _ => rfl⟩
    · obtain ⟨e, he, hr⟩ := residue_mem_iff_exists E w q.2
      exact ⟨e, he, Subtype.ext hr, fun h' => absurd h' h⟩
  choose lift h_lift_4 h_lift_10 h_lift using hex
  obtain ⟨P, h_p_def_4⟩ : ∃ P, P = apply_add_hom_to_coeffs lift Q := ⟨_, rfl⟩
  have hPc : ∀ d, P.coeff d = lift (Q.coeff d) := fun d => by
    rw [h_p_def_4, map_coeff_apply lift (h_lift 0 rfl)]
  have hP : ∀ d, w (algebraMap E Φ (P.coeff d)) ≤ 1 := fun d => by rw [hPc]; exact h_lift_4 _
  obtain ⟨hle, hres⟩ := aeval_residue_commute w t ht P hP
  have hQ' : apply_add_hom_to_coeffs (residue_map_of_element E w) P = Q := by
    ext d
    rw [map_coeff_apply _ (residue_map_zero_residue_map_valuation_subring_2_3 E w), hPc, h_lift_10]
  rw [hQ', hQ] at hres
  have hlt := (valuation_trunc_eq_zero_iff_strict_lt w hle).1 hres
  obtain ⟨d0, moller_character_formula⟩ := exists_coeff_ne_zero kernel_nonzero
  have hu : w (algebraMap E Φ (P.coeff d0)) = 1 := by
    refine le_antisymm (hP d0) (not_lt.1 fun h => moller_character_formula ?_)
    rw [← h_lift_10 (Q.coeff d0), ← hPc d0]
    exact Subtype.ext ((valuation_trunc_eq_zero_iff_strict_lt w (hP d0)).2 h)
  have hmem : d0 ∈ P.support := by
    rw [mem_support_iff]
    intro h0
    rw [h0, map_zero, map_zero] at hu
    exact zero_ne_one hu
  rw [hG P] at hlt
  have h1 : (1 : ℝ≥0) ≤ P.support.sup fun d => (w.comap (algebraMap E Φ)) (P.coeff d) := by
    rw [← hu]
    exact Finset.le_sup (f := fun d => (w.comap (algebraMap E Φ)) (P.coeff d)) hmem
  exact lt_irrefl _ (h1.trans_lt hlt)

private theorem algebraic_independent_implies_dual (w : Valuation Φ ℝ≥0) {g : ℕ} (t : Fin g → Φ) (ht : ∀ j, w (t j) ≤ 1)
    (hI : AlgebraicIndependent (residue_subfield_closure w (Set.range (algebraMap E Φ))) (residue_map_dual_number_valuation w ∘ t)) :
    Dual.valuation_subring_condition_Frame (w.comap (algebraMap E Φ)) w t := by
  intro P
  rcases P.support.eq_empty_or_nonempty with he | kernel_nonzero
  · obtain rfl := support_eq_empty.1 he
    simp
  obtain ⟨d0, moller_character_formula, hmax⟩ :=
    Finset.exists_max_image P.support (fun d => w (algebraMap E Φ (P.coeff d))) kernel_nonzero
  have ha : P.coeff d0 ≠ 0 := mem_support_iff.1 moller_character_formula
  have hM : 0 < w (algebraMap E Φ (P.coeff d0)) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 ha
  have hbound : ∀ d, w (algebraMap E Φ (P.coeff d)) ≤ w (algebraMap E Φ (P.coeff d0)) := by
    intro d
    by_cases hd : d ∈ P.support
    · exact hmax d hd
    · rw [notMem_support_iff.1 hd, map_zero, map_zero]
      exact zero_le
  have hsup : (P.support.sup fun d => (w.comap (algebraMap E Φ)) (P.coeff d)) =
      w (algebraMap E Φ (P.coeff d0)) :=
    le_antisymm (Finset.sup_le fun d _ => hbound d)
      (Finset.le_sup (f := fun d => (w.comap (algebraMap E Φ)) (P.coeff d)) moller_character_formula)
  rw [hsup]
  obtain ⟨P', h_p_def⟩ : ∃ P', P' = C (P.coeff d0)⁻¹ * P := ⟨_, rfl⟩
  have hP' : ∀ d, w (algebraMap E Φ (P'.coeff d)) ≤ 1 := by
    intro d
    rw [h_p_def, coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀, inv_mul_le_iff₀ hM, mul_one]
    exact hbound d
  obtain ⟨hle, hres⟩ := aeval_residue_commute w t ht P' hP'
  have h_measure_bound : apply_add_hom_to_coeffs (residue_map_of_element E w) P' ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : MvPolynomial (Fin g) _ => p.coeff d0) h0
    rw [map_coeff_apply _ (residue_map_zero_residue_map_valuation_subring_2_3 E w), h_p_def, coeff_C_mul, inv_mul_cancel₀ ha, MvPolynomial.coeff_zero] at h1
    have h2 : residue_map_dual_number_valuation w (algebraMap E Φ 1) = 0 := congrArg Subtype.val h1
    rw [map_one, valuation_residue_one] at h2
    exact one_ne_zero h2
  have complex_sign_to_zmod2 : w (aeval t P') = 1 := by
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    rw [(valuation_trunc_eq_zero_iff_strict_lt w hle).2 hlt] at hres
    exact h_measure_bound (algebraicIndependent_iff.1 hI _ hres.symm)
  rw [h_p_def, map_mul, aeval_C, map_mul, map_inv₀, map_inv₀, inv_mul_eq_one₀ hM.ne'] at complex_sign_to_zmod2
  exact complex_sign_to_zmod2.symm

theorem algebraic_independence_residue_equiv_main : algebraic_independence_residue_equiv := by
  intro E Φ _ _ b w g t ht
  letI := b.toAlgebra
  exact ⟨dual_independent_implies_algebraic_independent w t ht, algebraic_independent_implies_dual w t ht⟩

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.residue_map_valuation_subring
