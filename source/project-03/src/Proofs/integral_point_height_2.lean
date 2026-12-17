module
public import Proofs.integral_elliptic_polynomials
public import Proofs.elliptic_descent_height

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.Integral
open NumberField Height Module diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_3.matrix_filtration_data

theorem integral_point_height_bound (hloc : valuation_bounds_on_elliptic_points) {F : Type} [Field F] [NumberField F]
    {a b c x y : F} {E : ℝ} (hc : c ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (h_separation_3 : y ^ 2 = x ^ 3 + a * x + b)
    (hx : x ≠ 0) (hy : y ≠ 0) (hdy : 3 * x ^ 2 + a ≠ 0) (hx1 : x + 1 ≠ 0) (hy1 : y + 1 ≠ 0)
    (hint : ∀ w : FinitePlace F, w 6 = 1 → w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 →
      w x ≤ 1)
    (h_j_bound_2 : height_bound_condition_implicit_height_bound_framework (integral_discriminant_tuple a b c) (integral_x_coords a x y) (integral_denominators a x y) E) :
    normalized_log_height_integral_point_heights a b x - 1 ≤ E / finrank ℚ F := by
  classical
  have reduction_coordinate_height_dichotomy : (6 : F) ≠ 0 := by norm_num
  set S : Finset F := (Finset.univ.image (integral_discriminant_tuple a b c)).filter (· ≠ 0) with h_s_def_3
  have hS : ∀ s ∈ S, s ≠ 0 := fun s hs => (Finset.mem_filter.1 hs).2
  have image_in_v : ∀ j, integral_discriminant_tuple a b c j ≠ 0 → integral_discriminant_tuple a b c j ∈ S := fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩
  have hunit : ∀ w : FinitePlace F, (∀ s ∈ S, w s = 1) → ∀ j, w (integral_discriminant_tuple a b c j) ≤ 1 := by
    intro w hw j
    by_cases hj : integral_discriminant_tuple a b c j = 0
    · rw [hj, map_zero]; exact zero_le_one
    · exact (hw _ (image_in_v j hj)).le
  have cone_satisfaction_2 : ∀ w : FinitePlace F, (∀ s ∈ S, w s = 1) →
      w 6 = 1 ∧ w a ≤ 1 ∧ w b ≤ 1 ∧ w x ≤ 1 ∧ w (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
    intro w hw
    have nonzero_weight_existence_main_implication_chains_2 : w 6 = 1 := by simpa [integral_discriminant_tuple] using hw _ (image_in_v 3 (by simp [integral_discriminant_tuple]))
    have e_map_i_idempotent : w c = 1 := by simpa [integral_discriminant_tuple] using hw _ (image_in_v 2 (by simpa [integral_discriminant_tuple] using hc))
    have h_deficiency_eq : w (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
      simpa [integral_discriminant_tuple] using hw _ (image_in_v 4 (by simpa [integral_discriminant_tuple] using hΔ))
    have idempotent_commutes_with_a : w a ≤ 1 := by simpa [integral_discriminant_tuple] using hunit w hw 0
    have matrix_dim : w b ≤ 1 := by simpa [integral_discriminant_tuple] using hunit w hw 1
    exact ⟨nonzero_weight_existence_main_implication_chains_2, idempotent_commutes_with_a, matrix_dim, hint w nonzero_weight_existence_main_implication_chains_2 e_map_i_idempotent idempotent_commutes_with_a matrix_dim h_deficiency_eq, h_deficiency_eq⟩
  obtain ⟨p, q, hq, hle⟩ := descent_height_bound hloc S hS h_separation_3 hx hy hdy cone_satisfaction_2
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have kernel_nonzero : ∀ i, integral_step_denominator a x y i ≠ 0 := by
    intro i; fin_cases i <;> simp [integral_step_denominator, hx, hy, hdy, hx1, hy1, h2, reduction_coordinate_height_dichotomy]
  have left_kernel_of_one_minus_eps := h_j_bound_2 (fun v _ => integral_index_map (p v)) (fun w _ => integral_index_map (q w))
    (fun v => by rw [denominators_via_index_map]; exact kernel_nonzero _)
    (fun w => by rw [denominators_via_index_map]; exact kernel_nonzero _)
  have hfin : ∀ w : FinitePlace F, ¬ ((∀ j, integral_discriminant_tuple a b c j ≠ 0 → w (integral_discriminant_tuple a b c j) = 1) ∧
      ∃ _ : Unit, w (integral_x_coords a x y (integral_index_map (q w))) ≠ 1) := by
    rintro w ⟨cubic_diophantine_bound_for_helper_fn, -, hs⟩
    apply hs
    rw [x_coords_via_index_map]
    refine hq w fun t ht => ?_
    obtain ⟨height_eq_one_when_in_ring, height_of_finite_family_nonneg⟩ := Finset.mem_filter.1 ht
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 height_eq_one_when_in_ring
    exact cubic_diophantine_bound_for_helper_fn j height_of_finite_family_nonneg
  simp only [hfin, denominators_via_index_map, ite_false, sub_zero] at left_kernel_of_one_minus_eps
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  calc normalized_log_height_integral_point_heights a b x - 1 ≤ _ := hle
    _ ≤ E / finrank ℚ F := by rw [heights_valuations_kahler.normalized_log_sum_heights_valuations_kahler]; gcongr

end valuation_height_bounds_3.Integral
