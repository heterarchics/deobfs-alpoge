module
public import Proofs.weierstrass_torsion_valuation

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField WeierstrassCurve Polynomial
open scoped Classical

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma eq_one_of_mul_eq_one_le_one {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] {a b : Γ}
    (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma valuation_of_int_le_one (n : ℤ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private lemma valuation_six_p_implies_components {p : ℕ} (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L 6 = 1 ∧ w.valuation L 12 = 1 ∧
      w.valuation L (p : L) = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by simpa using valuation_of_int_le_one w 2
  have h3 : w.valuation L 3 ≤ 1 := by simpa using valuation_of_int_le_one w 3
  have hp : w.valuation L (p : L) ≤ 1 := by simpa using valuation_of_int_le_one w p
  have reduction_coordinate_height_dichotomy : w.valuation L 6 = w.valuation L 2 * w.valuation L 3 := by
    rw [← map_mul]; norm_num
  rw [map_mul, reduction_coordinate_height_dichotomy] at h
  have h23 : w.valuation L 2 * w.valuation L 3 = 1 :=
    eq_one_of_mul_eq_one_le_one (mul_le_one' h2 h3) hp h
  have e2 := eq_one_of_mul_eq_one_le_one h2 h3 h23
  have eval_rename_sum_inr_eq_aeval_map := eq_one_of_mul_eq_one_le_one h3 h2 (by rw [mul_comm]; exact h23)
  have poly_range_in_domain := eq_one_of_mul_eq_one_le_one hp (mul_le_one' h2 h3) (by rw [mul_comm]; exact h)
  refine ⟨e2, eval_rename_sum_inr_eq_aeval_map, by rw [reduction_coordinate_height_dichotomy, e2, eval_rename_sum_inr_eq_aeval_map, one_mul], ?_, poly_range_in_domain⟩
  rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, e2, eval_rename_sum_inr_eq_aeval_map, one_mul, one_mul]

omit [NumberField L] in
private lemma nonzero_point_is_some {W : WeierstrassCurve L} (P : W.toAffine.Point) (hP : P ≠ 0) :
    ∃ (x y : L) (h : W.toAffine.Nonsingular x y), P = Affine.Point.some x y h := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact ⟨x, y, h, rfl⟩

omit [NumberField L] in
private lemma xrep_zero_determines_point_up_to_sign {W : WeierstrassCurve L} {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  obtain ⟨x₁, y₁, h₁, rfl⟩ := nonzero_point_is_some P hP
  obtain ⟨x₂, y₂, h₂, rfl⟩ := nonzero_point_is_some Q hQ
  apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  simp only [Affine.Point.xRep_some] at h ⊢
  simp only [Matrix.cons_val_zero] at h
  rw [h]

private lemma p_torsion_point_valuation_bound (hI : torsion_point_valuation_bound_valuation_height_bounds_5) {W : WeierstrassCurve L}
    (h_ne_zero_right : W.Δ ≠ 0) (hΔ : w.valuation L W.Δ = 1) (hc : w.valuation L (W.c₄ ^ 3) ≤ 1)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) {p : ℕ} (hp : p.Prime)
    (h_not_in_ideal_2 : w.valuation L (6 * p : L) = 1) {x y : L} (h : W.toAffine.Nonsingular x y)
    (hP : p • (Affine.Point.some x y h : W.toAffine.Point) = 0) :
    w.valuation L x ≤ 1 ∧ w.valuation L y ≤ 1 := by
  obtain ⟨h2, -, -, h12, -⟩ := valuation_six_p_implies_components w h_not_in_ideal_2
  have hb₂ : W.b₂ = 0 := by simp [WeierstrassCurve.b₂, ha₁, ha₂]
  obtain ⟨hx, hy⟩ := hI L W w p x y h h_ne_zero_right hp h_not_in_ideal_2 (hc.trans hΔ.ge) hP
  rw [hb₂, add_zero, hΔ, map_pow, pow_le_one_iff (by norm_num), map_mul, h12, one_mul] at hx
  rw [ha₁, ha₃, zero_mul, add_zero, add_zero, hΔ, map_pow, pow_le_one_iff (by norm_num), map_mul,
    h2, one_mul] at hy
  exact ⟨hx, hy⟩

private lemma distinct_torsion_points_x_diff_valuation_one (hI : torsion_point_valuation_bound_valuation_height_bounds_5) (left_kernel_of_one_minus_eps : torsion_point_injectivity)
    {W : WeierstrassCurve L} (h_ne_zero_right : W.Δ ≠ 0) (hΔ : w.valuation L W.Δ = 1)
    (hc : w.valuation L (W.c₄ ^ 3) ≤ 1) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (h_a4_zero : w.valuation L W.a₄ ≤ 1) {p : ℕ} (hp : p.Prime) (h_not_in_ideal_2 : w.valuation L (6 * p : L) = 1)
    {x₁ y₁ x₂ y₂ : L} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hP : p • (Affine.Point.some x₁ y₁ h₁ : W.toAffine.Point) = 0)
    (hQ : p • (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) = 0)
    (hQP : (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) ≠ Affine.Point.some x₁ y₁ h₁)
    (points_distinct : (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) ≠ -Affine.Point.some x₁ y₁ h₁) :
    w.valuation L (x₁ - x₂) = 1 := by
  obtain ⟨h2, -, -, h12, -⟩ := valuation_six_p_implies_components w h_not_in_ideal_2
  obtain ⟨hx₁, hy₁⟩ := p_torsion_point_valuation_bound w hI h_ne_zero_right hΔ hc ha₁ ha₂ ha₃ hp h_not_in_ideal_2 h₁ hP
  obtain ⟨hx₂, hy₂⟩ := p_torsion_point_valuation_bound w hI h_ne_zero_right hΔ hc ha₁ ha₂ ha₃ hp h_not_in_ideal_2 h₂ hQ
  refine le_antisymm ((w.valuation L).map_sub_le hx₁ hx₂) (not_lt.1 fun hlt => ?_)
  have e₁ := (Affine.equation_iff ..).1 h₁.1
  have e₂ := (Affine.equation_iff ..).1 h₂.1
  have key : (y₁ - y₂) * (y₁ + y₂) = (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) := by
    simp only [ha₁, ha₂, ha₃] at e₁ e₂
    linear_combination e₁ - e₂
  have h_prod_bound : w.valuation L (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) ≤ 1 := by
    have s1 : w.valuation L (x₁ ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx₁ 2
    have s2 : w.valuation L (x₁ * x₂) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx₁ hx₂
    have main_theorem_chain_2_main_implication_chains : w.valuation L (x₂ ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx₂ 2
    exact (w.valuation L).map_add_le ((w.valuation L).map_add_le
      ((w.valuation L).map_add_le s1 s2) main_theorem_chain_2_main_implication_chains) h_a4_zero
  have h_j_bound_2 : w.valuation L (y₁ - y₂) * w.valuation L (y₁ + y₂) < 1 := by
    rw [← map_mul, key, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h_prod_bound) hlt
  have hx12 : w.valuation L ((12 * (x₁ - x₂)) ^ 6) < w.valuation L W.Δ := by
    rw [hΔ, map_pow, pow_lt_one_iff (by norm_num), map_mul, h12, one_mul]; exact hlt
  by_cases hd : w.valuation L (y₁ - y₂) < 1
  · obtain ⟨rfl, rfl⟩ := left_kernel_of_one_minus_eps L W w p x₁ y₁ x₂ y₂ h₁ h₂ h_ne_zero_right hp h_not_in_ideal_2 (hc.trans hΔ.ge) hP hQ hx12
      (by rw [ha₁, zero_mul, add_zero, hΔ, map_pow, pow_lt_one_iff (by norm_num), map_mul, h2,
        one_mul]; exact hd)
    exact hQP rfl
  · have moller_column_decomposition : w.valuation L (y₁ - y₂) = 1 :=
      le_antisymm ((w.valuation L).map_sub_le hy₁ hy₂) (not_lt.1 hd)
    rw [moller_column_decomposition, one_mul] at h_j_bound_2
    have hneg : W.toAffine.negY x₂ y₂ = -y₂ := by simp [Affine.negY, ha₁, ha₃]
    have n_lt_q : p • (-Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) = 0 := by
      rw [smul_neg, hQ, neg_zero]
    rw [Affine.Point.neg_some] at n_lt_q
    obtain ⟨rfl, hy⟩ := left_kernel_of_one_minus_eps L W w p x₁ y₁ x₂ (W.toAffine.negY x₂ y₂) h₁ _ h_ne_zero_right hp h_not_in_ideal_2
      (hc.trans hΔ.ge) hP n_lt_q hx12
      (by rw [ha₁, zero_mul, add_zero, hΔ, map_pow, pow_lt_one_iff (by norm_num), map_mul, h2,
        one_mul, hneg, sub_neg_eq_add]; exact h_j_bound_2)
    have hPQ : (Affine.Point.some x₁ y₁ h₁ : W.toAffine.Point) = -Affine.Point.some x₁ y₂ h₂ := by
      rw [Affine.Point.neg_some]
      subst hy
      rfl
    exact points_distinct (by rw [hPQ, neg_neg])


private lemma distinct_torsion_points_x_diff_valuation_one_abstract (hI : torsion_point_valuation_bound_valuation_height_bounds_5) (left_kernel_of_one_minus_eps : torsion_point_injectivity)
    {W : WeierstrassCurve L} (h_ne_zero_right : W.Δ ≠ 0) (hΔ : w.valuation L W.Δ = 1)
    (hc : w.valuation L (W.c₄ ^ 3) ≤ 1) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (h_a4_zero : w.valuation L W.a₄ ≤ 1) {p : ℕ} (hp : p.Prime) (h_not_in_ideal_2 : w.valuation L (6 * p : L) = 1)
    {P Q : W.toAffine.Point} (hP0 : P ≠ 0) (h_log_height_nonneg : Q ≠ 0) (hP : p • P = 0) (hQ : p • Q = 0)
    (hQP : Q ≠ P) (points_distinct : Q ≠ -P) : w.valuation L (P.xRep 0 - Q.xRep 0) = 1 := by
  obtain ⟨x₁, y₁, h₁, rfl⟩ := nonzero_point_is_some P hP0
  obtain ⟨x₂, y₂, h₂, rfl⟩ := nonzero_point_is_some Q h_log_height_nonneg
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
  exact distinct_torsion_points_x_diff_valuation_one w hI left_kernel_of_one_minus_eps h_ne_zero_right hΔ hc ha₁ ha₂ ha₃ h_a4_zero hp h_not_in_ideal_2 h₁ h₂ hP hQ hQP points_distinct

private lemma prePsi_derivative_valuation_one (hI : torsion_point_valuation_bound_valuation_height_bounds_5) (left_kernel_of_one_minus_eps : torsion_point_injectivity)
    (hR : division_polynomial_vanishing) {W : WeierstrassCurve L} (h_ne_zero_right : W.Δ ≠ 0)
    (hΔ : w.valuation L W.Δ = 1) (hc : w.valuation L (W.c₄ ^ 3) ≤ 1) (ha₁ : W.a₁ = 0)
    (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (h_a4_zero : w.valuation L W.a₄ ≤ 1) {p : ℕ} (hp : p.Prime)
    (h_not_in_ideal_2 : w.valuation L (6 * p : L) = 1) (h5 : 5 ≤ p) (s : Finset W.toAffine.Point)
    (hs : s.card = p ^ 2) (homogeneous_submodule_as_span : ∀ Q ∈ s, p • Q = 0) {P : W.toAffine.Point} (hP0 : P ≠ 0)
    (hP : p • P = 0) : w.valuation L ((W.preΨ p).derivative.eval (P.xRep 0)) = 1 := by
  obtain ⟨-, -, -, -, h_selector_def⟩ := valuation_six_p_implies_components w h_not_in_ideal_2
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpL : ((p : ℤ) : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_proj_eq : (p : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have p_not_even : ¬ Even (p : ℤ) := Int.not_even_iff_odd.2 ((Int.odd_coe_nat p).2 hodd)
  have bounded_integral_power_and_root : ∀ Q : W.toAffine.Point, Q ≠ 0 → p • Q = 0 → (W.preΨ p).IsRoot (Q.xRep 0) :=
    fun Q h_log_height_nonneg hQ => (hR L W Q p h_ne_zero_right hodd h_proj_eq h_log_height_nonneg).1 hQ
  have rational_in_zmultiples_implies_zero : W.preΨ p ≠ 0 := W.preΨ_ne_zero hpL
  have total_coeff_degree : (W.preΨ p).natDegree = (p ^ 2 - 1) / 2 := by
    rw [W.natDegree_preΨ hpL]
    simp [p_not_even]
  have hlc : (W.preΨ p).leadingCoeff = p := by
    rw [W.leadingCoeff_preΨ hpL]
    simp [p_not_even]
  set t := s.erase 0 with ht
  set xs := t.image (fun Q => Q.xRep 0) with hxs
  have hmem : ∀ a ∈ xs, ∃ Q ∈ t, Q ≠ 0 ∧ p • Q = 0 ∧ Q.xRep 0 = a := by
    intro a ha
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨Q, hQ, Finset.ne_of_mem_erase hQ, homogeneous_submodule_as_span Q (Finset.mem_of_mem_erase hQ), rfl⟩
  have hsub : xs.val ≤ (W.preΨ p).roots := by
    refine (Multiset.le_iff_subset xs.nodup).2 fun a ha => ?_
    obtain ⟨Q, -, h_log_height_nonneg, hQ, rfl⟩ := hmem a ha
    exact (mem_roots rational_in_zmultiples_implies_zero).2 (bounded_integral_power_and_root Q h_log_height_nonneg hQ)
  have last_component : ∀ b ∈ xs, (t.filter fun Q => Q.xRep 0 = b).card ≤ 2 := by
    intro b hb
    obtain ⟨Q₀, -, h_aeval_ne_zero_6, -, rfl⟩ := hmem b hb
    calc (t.filter fun Q => Q.xRep 0 = Q₀.xRep 0).card ≤ ({Q₀, -Q₀} : Finset _).card := by
          refine Finset.card_le_card fun Q hQ => ?_
          rw [Finset.mem_filter] at hQ
          rcases xrep_zero_determines_point_up_to_sign (Finset.ne_of_mem_erase hQ.1) h_aeval_ne_zero_6 hQ.2 with h | h <;>
            simp [h]
      _ ≤ 2 := Finset.card_le_two
  have hcard : t.card ≤ 2 * xs.card := Finset.card_le_mul_card_image t 2 last_component
  have height_eq_one_when_in_ring : s.card - 1 ≤ t.card := Finset.pred_card_le_card_erase
  have hle : xs.card ≤ (W.preΨ p).natDegree :=
    (Multiset.card_le_card hsub).trans (card_roots' _)
  have h_card_eq_2 : xs.card = (W.preΨ p).natDegree := by omega
  have heq : (W.preΨ p).roots = xs.val :=
    (Multiset.eq_of_le_of_card_le hsub (by
      change Multiset.card (W.preΨ p).roots ≤ xs.card
      exact (card_roots' _).trans h_card_eq_2.ge)).symm
  have H_product_rule : W.preΨ p = C (p : L) * ∏ b ∈ xs, (X - C b) := by
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := W.preΨ p)
      (by rw [heq]; exact h_card_eq_2)
    rw [heq, hlc] at h
    rw [Finset.prod_eq_multiset_prod]
    exact h.symm
  have ha : P.xRep 0 ∈ xs := by
    rw [← Finset.mem_val, ← heq]
    exact (mem_roots rational_in_zmultiples_implies_zero).2 (bounded_integral_power_and_root P hP0 hP)
  have hderiv : (W.preΨ p).derivative.eval (P.xRep 0) =
      p * ∏ b ∈ xs.erase (P.xRep 0), (P.xRep 0 - b) := by
    rw [H_product_rule, ← Finset.mul_prod_erase xs (fun b => X - C b) ha]
    simp [derivative_mul, eval_prod]
  rw [hderiv, map_mul, h_selector_def, one_mul, map_prod]
  refine Finset.prod_eq_one fun b hb => ?_
  obtain ⟨hba, hb⟩ := Finset.mem_erase.1 hb
  obtain ⟨Q, -, h_log_height_nonneg, hQ, rfl⟩ := hmem b hb
  exact distinct_torsion_points_x_diff_valuation_one_abstract w hI left_kernel_of_one_minus_eps h_ne_zero_right hΔ hc ha₁ ha₂ ha₃ h_a4_zero hp h_not_in_ideal_2 hP0 h_log_height_nonneg hP hQ
    (fun h => hba (by rw [h])) (fun h => hba (by rw [h, Affine.Point.xRep_neg]))

omit [NumberField L] in
private lemma ell_invariants_at_zero (j₀ : ℤ) :
    (weierstrass_curve_j0_t j₀ (0 : L)).a₁ = 0 ∧ (weierstrass_curve_j0_t j₀ (0 : L)).a₂ = 0 ∧
      (weierstrass_curve_j0_t j₀ (0 : L)).a₃ = 0 ∧
      ((weierstrass_curve_j0_t j₀ (0 : L)).a₄ = -27 ∨ (weierstrass_curve_j0_t j₀ (0 : L)).a₄ = 0) ∧
      ((weierstrass_curve_j0_t j₀ (0 : L)).Δ = 6 ^ 6 * 3 ^ 3 ∨ (weierstrass_curve_j0_t j₀ (0 : L)).Δ = -(6 ^ 6 * 3 ^ 3)) ∧
      ((weierstrass_curve_j0_t j₀ (0 : L)).c₄ = 1296 ∨ (weierstrass_curve_j0_t j₀ (0 : L)).c₄ = 0) := by
  unfold weierstrass_curve_j0_t
  split_ifs
  · refine ⟨rfl, rfl, rfl, .inl rfl, .inl ?_, .inl ?_⟩ <;>
      norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.c₄]
  · refine ⟨rfl, rfl, rfl, .inr (by simp), .inr ?_, .inr ?_⟩ <;>
      norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.c₄]

theorem main_result_hypothesis_bundle : hypothesis_bundle_1 := by
  intro hI left_kernel_of_one_minus_eps hR L _ _ w j₀ p s _ hp h5 h_not_in_ideal_2 hs homogeneous_submodule_as_span P Q hP hQ hP0
  obtain ⟨ha₁, ha₂, ha₃, h_a4_zero, hΔ, hc₄⟩ := ell_invariants_at_zero (L := L) j₀
  obtain ⟨-, h3, reduction_coordinate_height_dichotomy, -, -⟩ := valuation_six_p_implies_components w h_not_in_ideal_2
  have h_ne_zero_right : (weierstrass_curve_j0_t j₀ (0 : L)).Δ ≠ 0 := by rcases hΔ with h | h <;> rw [h] <;> norm_num
  have h_aeval_cone_plus : w.valuation L (weierstrass_curve_j0_t j₀ (0 : L)).Δ = 1 := by
    rcases hΔ with h | h <;> simp [h, map_mul, map_pow, reduction_coordinate_height_dichotomy, h3]
  have h_s_c_ne_zero : w.valuation L ((weierstrass_curve_j0_t j₀ (0 : L)).c₄ ^ 3) ≤ 1 := by
    rcases hc₄ with h | h <;> rw [h]
    · rw [map_pow]; exact pow_le_one' (by simpa using valuation_of_int_le_one w 1296) 3
    · simp
  have h_valuation_le : w.valuation L (weierstrass_curve_j0_t j₀ (0 : L)).a₄ ≤ 1 := by
    rcases h_a4_zero with h | h <;> rw [h]
    · rw [Valuation.map_neg]; simpa using valuation_of_int_le_one w 27
    · simp
  refine ⟨?_, prePsi_derivative_valuation_one w hI left_kernel_of_one_minus_eps hR h_ne_zero_right h_aeval_cone_plus h_s_c_ne_zero ha₁ ha₂ ha₃ h_valuation_le hp h_not_in_ideal_2 h5 s hs homogeneous_submodule_as_span hP0 hP,
    fun h_log_height_nonneg hQP points_distinct => distinct_torsion_points_x_diff_valuation_one_abstract w hI left_kernel_of_one_minus_eps h_ne_zero_right h_aeval_cone_plus h_s_c_ne_zero ha₁ ha₂ ha₃ h_valuation_le hp h_not_in_ideal_2 hP0 h_log_height_nonneg hP hQ
      hQP points_distinct⟩
  obtain ⟨x, y, h, rfl⟩ := nonzero_point_is_some P hP0
  simpa using (p_torsion_point_valuation_bound w hI h_ne_zero_right h_aeval_cone_plus h_s_c_ne_zero ha₁ ha₂ ha₃ hp h_not_in_ideal_2 h hP).1

end valuation_height_bounds_4
