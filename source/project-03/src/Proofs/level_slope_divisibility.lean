module
public import Proofs.frame_existence_vanishing
public import Proofs.upper_triangle_scaling

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.additive_pair_structure

variable {g M : ℕ}

theorem divisibility_via_slope {level : ℕ → ℕ} {slope : ℕ → ℕ → ℕ} (h : slope_condition_holds level slope)
    (hM : 0 < M) (hdvd : level_product level g ∣ M) : multi_level_vanishing g M (iterate_Q slope g M) := by
  obtain ⟨hpos, h4, h_homogeneous_in_set⟩ := h g
  obtain ⟨h_diag_im_lower_bound, -, witt_vector_prop⟩ := h (g + 1)
  have level_dvd_m : level g ∣ M := (Dvd.intro _ rfl).trans hdvd
  have h_level_dvd : level (g + 1) ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  have boolean_component_weight : vanishing_implies_zero_frame_existence_vanishing_bounds g M (max 1 (slope g M)) := (h_homogeneous_in_set M hM level_dvd_m).mono (le_max_right _ _)
  have hv' : vanishing_implies_zero_frame_existence_vanishing_bounds (g + 1) M (max 1 (slope (g + 1) M)) :=
    (witt_vector_prop M hM h_level_dvd).mono (le_max_right _ _)
  have h1 : 1 ≤ max 1 (slope g M) := le_max_left _ _
  have h_coeff_eq_9 : 1 ≤ max 1 (slope (g + 1) M) := le_max_left _ _
  have h_nonneg_ratio : 4 ∣ M := h4.trans level_dvd_m
  unfold iterate_Q
  refine ⟨fun a => ?_, fun f => ?_, fun E => ?_, fun f c => ?_⟩
  · exact (frame_existence_single_frame_existence_vanishing_bounds hM boolean_component_weight h1 a).mono (by omega)
  · have left_kernel_of_one_minus_eps := frame_existence_general hM boolean_component_weight h1 f
    exact left_kernel_of_one_minus_eps.mono (by omega)
  · exact (frame_existence_family hM boolean_component_weight h1 E).mono (by omega)
  · exact (inductive_step_theta_vanishing hM h_nonneg_ratio (fun a => frame_existence_single_frame_existence_vanishing_bounds hM hv' h_coeff_eq_9 a) f c).mono (by omega)

theorem level_slope_monotonicity {level : ℕ → ℕ} {slope : ℕ → ℕ → ℕ} (h : slope_condition_holds level slope) :
    growth_bound_vanishing (level_product level) (double_sum_bound_frame_existence_vanishing_bounds slope) := by
  intro g
  refine ⟨Nat.mul_pos (h g).1 (h (g + 1)).1, fun M hM hdvd => ?_⟩
  have hle : iterate_Q slope g M ≤ double_sum_bound_frame_existence_vanishing_bounds slope (g + M) := by
    unfold double_sum_bound_frame_existence_vanishing_bounds
    calc iterate_Q slope g M ≤ ∑ M' ∈ Finset.range (g + M + 1), iterate_Q slope g M' :=
          Finset.single_le_sum (f := fun M' => iterate_Q slope g M') (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.2 (by omega))
      _ ≤ ∑ g' ∈ Finset.range (g + M + 2), ∑ M' ∈ Finset.range (g + M + 1), iterate_Q slope g' M' :=
          Finset.single_le_sum (f := fun g' => ∑ M' ∈ Finset.range (g + M + 1), iterate_Q slope g' M')
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector⟩ := divisibility_via_slope h hM hdvd
  exact ⟨fun a => (c1 a).mono hle, fun f => (c2 f).mono hle, fun E => (matrix_divisibility_implies_subspace_preservation E).mono hle,
    fun f c => (four_element_fin_vector f c).mono hle⟩

end bounded_height_framework.gaussian_theta_transformations.additive_pair_structure
