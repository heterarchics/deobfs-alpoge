import Proofs.jacobian_chart_compatibility
import Proofs.power_series_alg_equiv
import Proofs.chain_complex_exactness

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.algebra_equiv_truncation_coefficients

variable {R : Type} [CommRing R] {g : ℕ}

private theorem alg_equiv_preserves_truncation {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : graded_automorphism 1 Φ) (k : ℤ) (y : R⸨X⸩)
    (hy : ∀ m < k, y.coeff m = 0) : (∀ m < k, (Φ y).coeff m = 0) ∧ (Φ y).coeff k = y.coeff k := by
  obtain ⟨h1, h2⟩ := hΦ k y hy
  exact ⟨h1, by simpa using h2⟩

private theorem coeff_vanishes_below_neg_degree {C : step_function_structure_matrix_step_filtration_foundations R g} (hE : C.global_zeta_properties) (j : ℕ) (m : ℤ) (hm : m < -(j : ℤ)) :
    (C.f j).coeff m = 0 := by
  have := hE j (m + j) (by omega)
  simpa [step_function_structure_matrix_step_filtration_foundations.c] using this

private theorem natural_number_is_unit {k : ℕ} (h_j_bound_5 : IsUnit (small g : R)) (hk : 0 < k) (hle : k ≤ (4 * g + 2) ^ 4) :
    IsUnit (k : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hk hle)) h_j_bound_5

theorem diagonal_update_coefficient_relation (hS : main_structure_prop) {D D' : step_function_structure_matrix_step_filtration_foundations R g} (hg : 0 < g) (h_j_bound_5 : IsUnit (small g : R))
    (hD : D.good_hypotheses) (hE : D.global_zeta_properties) (h2g : D.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) (n : ℕ) (hn : 1 ≤ n)
    (β : Fin (2 * g) → R) (hβ : ∀ h : Fin (2 * g), 2 * g - h.1 < n → β h = 0)
    (hD' : D.transition_condition D.cardinality_delta_norm_bounds β D') (h : Fin (2 * g)) (hh : h.1 ∉ D.cardinality_delta_norm_bounds) :
    (2 * g - h.1 < n → D'.denominator_2 h.1 = D.denominator_2 h.1) ∧
      (2 * g - h.1 = n → (2 * g : ℕ) * D'.denominator_2 h.1 = (2 * g : ℕ) * D.denominator_2 h.1 - (D.top + n : ℕ) * β h) := by
  obtain ⟨h_witness_9, h_scaling_3, hr_intro, Φ, ⟨hΦ, mv_poly_bounded⟩, bilinear_form_neg_left⟩ := hD'
  have h_is_unit_12 : IsUnit ((2 * g : ℕ) : R) :=
    natural_number_is_unit h_j_bound_5 (by omega) (le_trans (by omega) (Nat.le_self_pow (by norm_num) _))
  have v_le_bound_expr : ∀ m : ℤ, (Φ (single (-(2 * g : ℕ) : ℤ) 1) - single (-(2 * g : ℕ) : ℤ) 1).coeff m =
      -∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff m := by
    intro m
    have := congrArg (fun y : R⸨X⸩ => y.coeff m) bilinear_form_neg_left
    simp only [step_function_structure_matrix_step_filtration_foundations.snd_via_image, map_add, map_sum, alg_equiv_smul, h2g, HahnSeries.coeff_add, HahnSeries.coeff_sum,
      HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [HahnSeries.coeff_sub]
    linear_combination this
  have h_homogeneous_in_set : ∀ h' : Fin (2 * g), ∀ m < -(h'.1 : ℤ), (Φ (D.f h')).coeff m = 0 :=
    fun h' m hm => (alg_equiv_preserves_truncation hΦ (-(h'.1 : ℤ)) _ (coeff_vanishes_below_neg_degree hE h'.1)).1 m hm
  have hy : ∀ m < -((2 * g : ℕ) : ℤ), (single (-((2 * g : ℕ) : ℤ)) (1 : R)).coeff m = 0 :=
    fun m hm => HahnSeries.coeff_single_of_ne (by omega)

  set s : R⸨X⸩ := single 1 1 with h_s_def
  have reduce_polynomial_identity_to_S : ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ m' : ℤ, m' < (m : ℤ) + 1 → (Φ s - s).coeff m' = 0 := by
    intro m hm1 hmn
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro m' hm'
      obtain ⟨h1, h2⟩ := alg_equiv_preserves_truncation hΦ 1 s (fun m hm => HahnSeries.coeff_single_of_ne (by omega))
      rw [HahnSeries.coeff_sub]
      rcases lt_or_eq_of_le (show m' ≤ 1 by omega) with hlt | rfl
      · rw [h1 m' hlt, HahnSeries.coeff_single_of_ne (by omega), sub_zero]
      · rw [h2, sub_self]
    | succ m hm1 ih =>
      have ih' := ih (by omega)
      intro m' hm'
      rcases lt_or_eq_of_le (show m' ≤ (m : ℤ) + 1 by omega) with hlt | rfl
      · exact ih' m' hlt
      have hc := (power_series_coefficient_shift.alg_equiv_shift_coefficient_formula Φ hΦ m (by exact_mod_cast hm1) ih' _ _ hy).2
      rw [v_le_bound_expr, HahnSeries.coeff_single_same, mul_one] at hc
      have hsum : ∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff (-((2 * g : ℕ) : ℤ) + m) = 0 := by
        refine Finset.sum_eq_zero fun h' _ => ?_
        by_cases hb : β h' = 0
        · rw [hb, zero_mul]
        · have : ¬ 2 * g - h'.1 < n := fun hlt => hb (hβ h' hlt)
          rw [h_homogeneous_in_set h' _ (by have := h'.2; omega), mul_zero]
      rw [hsum, neg_zero] at hc
      have ha : (Φ s).coeff ((m : ℤ) + 1) = 0 := by
        have h0 : ((2 * g : ℕ) : R) * (Φ s).coeff ((m : ℤ) + 1) = 0 := by
          have := hc.symm
          rw [← h_s_def] at this
          push_cast at this ⊢
          linear_combination -this
        exact (h_is_unit_12.mul_right_eq_zero).mp h0
      rw [HahnSeries.coeff_sub, ha, HahnSeries.coeff_single_of_ne (by omega), sub_zero]

  have h_find_spec := reduce_polynomial_identity_to_S n hn le_rfl
  have htop : D.top ∈ D.cardinality_delta_norm_bounds := by
    have kernel_nonzero : D.cardinality_delta_norm_bounds.Nonempty := Finset.card_pos.mp (by rw [hD.card]; exact hg)
    obtain ⟨i, hi, i_eq_s⟩ := Finset.exists_mem_eq_sup D.cardinality_delta_norm_bounds kernel_nonzero id
    unfold step_function_structure_matrix_step_filtration_foundations.top
    rw [i_eq_s]
    exact hi
  have hle : ∀ i ∈ D.cardinality_delta_norm_bounds, i ≤ D.top := fun i hi => Finset.le_sup (f := id) hi
  have h_in_ideal_prod : D'.top = D.top := by unfold step_function_structure_matrix_step_filtration_foundations.top; rw [hr_intro]
  have h_infimum := h.2
  set J := D.top + 2 * g - h.1 with hj_def
  have not_in_delta_bounds : J ∉ D.cardinality_delta_norm_bounds := fun left_kernel_of_one_minus_eps => by have := hle J left_kernel_of_one_minus_eps; omega
  have h_k_exists : D'.global_zeta_properties := complex_exactness_coefficient_transfer.exactness_transfers_between_complexes hS hD hE h_scaling_3 hr_intro ⟨hΦ, mv_poly_bounded⟩
  have h_y_exists_6 : Φ (D.f J) ∈ D'.ring := by
    rw [← mv_poly_bounded]
    exact Subalgebra.mem_map.mpr ⟨D.f J, Algebra.subset_adjoin ⟨J, rfl⟩, rfl⟩
  have det_ne_zero_5 : (D.f J).coeff (-(J : ℤ)) = 1 := by
    have := hD.valuation_subring_span_decomposition J not_in_delta_bounds J not_in_delta_bounds
    simpa using this
  obtain ⟨equiv_truncation, h_anti_commute⟩ := alg_equiv_preserves_truncation hΦ (-(J : ℤ)) (D.f J) (coeff_vanishes_below_neg_degree hE J)
  rw [det_ne_zero_5] at h_anti_commute
  have hδ := power_series_coefficient_shift.alg_equiv_shift_coefficient_formula Φ hΦ n (by exact_mod_cast hn) h_find_spec (-(J : ℤ)) (D.f J) (coeff_vanishes_below_neg_degree hE J)
  simp only [← h_s_def] at hδ
  have exp_nilpotent_intertiner : 2 * g - h.1 ≤ n → (Φ (D.f J)).coeff (-(D.top : ℤ)) = D'.denominator_2 h.1 := by
    intro hw
    have hb := ((hS.ring_span_char R g D' h_scaling_3).1 (Φ (D.f J))).mp h_y_exists_6
    have hsupp : Function.support (fun l : ℕ => (Φ (D.f J)).coeff (-(l : ℤ)) • D'.f l) ⊆
        ↑(Finset.range (J + 1)) := by
      intro l hl
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hc
      apply hl
      simp only
      rw [equiv_truncation _ (by omega), zero_smul]
    rw [finsum_eq_sum_of_support_subset _ hsupp] at hb
    have hc := congrArg (fun y : R⸨X⸩ => y.coeff (-(D.top : ℤ))) hb
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at hc
    rw [hc, Finset.sum_eq_single J]
    · rw [h_anti_commute, one_mul]
      simp only [step_function_structure_matrix_step_filtration_foundations.denominator_2, h_in_ideal_prod]
      rfl
    · intro l hl h_compat_2
      have h_lam_le_j_2 : l < J := by simp only [Finset.mem_range] at hl; omega
      by_cases hlg : l ∈ D.cardinality_delta_norm_bounds
      · rw [h_scaling_3.zero l (hr_intro ▸ hlg), HahnSeries.coeff_zero, mul_zero]
      by_cases hlt : l < D.top
      · rw [coeff_vanishes_below_neg_degree h_k_exists l _ (by omega), mul_zero]
      have hlt' : D.top < l := by
        rcases lt_or_eq_of_le (not_lt.mp hlt) with h' | h'
        · exact h'
        · exact absurd (h' ▸ htop) hlg
      have h1 : (Φ (D.f J)).coeff (-(l : ℤ)) = (D.f J).coeff (-(l : ℤ)) := by
        have := hδ.1 (-(l : ℤ)) (by omega)
        rw [HahnSeries.coeff_sub] at this
        exact sub_eq_zero.mp this
      rw [h1, hD.valuation_subring_span_decomposition J not_in_delta_bounds l hlg]
      simp [show l ≠ J by omega]
    · intro j_prime_eq_j
      simp at j_prime_eq_j
  have h_coeff_decomp : (Φ (D.f J)).coeff (-(D.top : ℤ)) = D.denominator_2 h.1 + (Φ (D.f J) - D.f J).coeff (-(D.top : ℤ)) := by
    rw [HahnSeries.coeff_sub, step_function_structure_matrix_step_filtration_foundations.denominator_2]
    ring
  refine ⟨fun hlt => ?_, fun heq => ?_⟩
  · rw [← exp_nilpotent_intertiner (by omega), h_coeff_decomp, hδ.1 _ (by omega), add_zero]
  have ha : ((2 * g : ℕ) : R) * (Φ s).coeff ((n : ℤ) + 1) = β h := by
    have hc := (power_series_coefficient_shift.alg_equiv_shift_coefficient_formula Φ hΦ n (by exact_mod_cast hn) h_find_spec _ _ hy).2
    rw [v_le_bound_expr, HahnSeries.coeff_single_same, mul_one] at hc
    have hsum : ∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff (-((2 * g : ℕ) : ℤ) + n) = β h := by
      rw [Finset.sum_eq_single h]
      · have he : -((2 * g : ℕ) : ℤ) + n = -(h.1 : ℤ) := by omega
        rw [he, (alg_equiv_preserves_truncation hΦ _ _ (coeff_vanishes_below_neg_degree hE h.1)).2,         hD.valuation_subring_span_decomposition h.1 hh h.1 hh]
        simp
      · intro h' _ kernel_nonzero
        by_cases hb : β h' = 0
        · rw [hb, zero_mul]
        · have : ¬ 2 * g - h'.1 < n := fun hlt => hb (hβ h' hlt)
          have hne' : h'.1 ≠ h.1 := fun e => kernel_nonzero (Fin.ext e)
          have := h'.2
          rw [h_homogeneous_in_set h' _ (by omega), mul_zero]
      · intro habs
        exact absurd (Finset.mem_univ h) habs
    rw [hsum, ← h_s_def] at hc
    push_cast at hc ⊢
    linear_combination hc
  have h_j_le_pow_n : J = D.top + n := by omega
  rw [← exp_nilpotent_intertiner (by omega), h_coeff_decomp, show -(D.top : ℤ) = -(J : ℤ) + (n : ℤ) by omega, hδ.2, det_ne_zero_5, ← ha, h_j_le_pow_n]
  push_cast
  ring

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.algebra_equiv_truncation_coefficients
