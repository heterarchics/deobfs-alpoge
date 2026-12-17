module
public import Proofs.transcendence_criterion

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.additive_pair_structure

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem two_pow_le_frame_existence_vanishing_bounds_2 (g : ℕ) : 2 ^ g ≤ factorial_power_bound_b g := by
  unfold factorial_power_bound_b
  refine le_trans (Nat.pow_le_pow_right two_pos ?_) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

private theorem two_pow_le_frame_existence_vanishing_bounds_3 (g : ℕ) : 2 ^ g ≤ factorial_power_bound_frame_existence_vanishing_bounds_3 g := by
  unfold factorial_power_bound_frame_existence_vanishing_bounds_3
  refine le_trans (Nat.pow_le_pow_right two_pos ?_) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

theorem frame_existence_single_frame_existence_vanishing_bounds (hM : 0 < M) {C : ℕ} (h_homogeneous_in_set : vanishing_implies_zero_frame_existence_vanishing_bounds g M C) (hC : 1 ≤ C)
    (a : derivation_rank_kernel_structure g M) :
    frame_dependent_vanishing (aux_sum_bound g M 1 (2 ^ g) 0 C 1) M 1 fun τ => theta_series_zero_linear_term M τ a := by
  refine main_transcendence_criterion_frame_existence_vanishing_bounds hM h_homogeneous_in_set hC le_rfl le_rfl one_pos _ (scaled_matrix_function M a) (fun κ => frame_element_to_function κ a)
    (eisenstein_series_in_lattice M a) (fun x => by rw [eval_of_single_coefficient, pow_one]) (fun Γ => ?_)
    fun κ => (main_bound_d1 hM (κ.1 a)).bound_predicate_pow_M hM _
  rw [character_evaluation_recovers_lattice hM, Nat.cast_one, one_smul]

theorem frame_existence_general (hM : 0 < M) {C : ℕ} (h_homogeneous_in_set : vanishing_implies_zero_frame_existence_vanishing_bounds g M C) (hC : 1 ≤ C)
    (f : Frame g M) :
    frame_dependent_vanishing (aux_sum_bound g M (exponent_factor_b g) (factorial_power_bound_b g) (exponent_factor_c g) C (M ^ (2 * triangular_number_frame_existence_vanishing_bounds g))) M (dimension_formula_g g)
      fun τ => extended_frame_determinant M τ f := by
  refine main_transcendence_criterion_frame_existence_vanishing_bounds (k := dimension_formula_g g) hM h_homogeneous_in_set hC (by unfold dimension_formula_g; omega) (two_pow_le_frame_existence_vanishing_bounds_2 g)
    (pow_pos hM _) _ (frame_polynomial_gaussian_theta_transformations M f) (fun κ => ((M : ℂ) ^ (2 * triangular_number_frame_existence_vanishing_bounds g)) • frame_to_function κ f)
    (frame_product_in_lattice M f) (eval_of_frame_construction M f) (fun Γ => ?_) fun κ => ?_
  · rw [map_smul, frame_eval_on_frame_map_eq hM, Nat.cast_pow]
  · rw [frame_to_function, smul_comm]
    exact (scaled_frame_is_in_lattice hM (κ.1 ∘ f)).bound_predicate_pow_M hM _

theorem frame_existence_family (hM : 0 < M) {C : ℕ} (h_homogeneous_in_set : vanishing_implies_zero_frame_existence_vanishing_bounds g M C) (hC : 1 ≤ C)
    (E : Fin g → derivation_rank_kernel_structure g M) :
    frame_dependent_vanishing (aux_sum_bound g M (g + 2) (factorial_power_bound_frame_existence_vanishing_bounds_3 g) (exponent_factor_a g) C (M ^ g)) M (g + 2)
      fun τ => determinant_of_column_matrix M τ E := by
  refine main_transcendence_criterion_frame_existence_vanishing_bounds hM h_homogeneous_in_set hC (by omega) (two_pow_le_frame_existence_vanishing_bounds_3 g) (pow_pos hM _) _ (frame_determinant_element M E)
    (fun κ => ((M : ℂ) ^ g) • vector_to_function κ E) (multi_eisenstein_in_lattice M E) (eval_of_family_construction_gaussian_theta_transformations M E)
    (fun Γ => ?_) fun κ => ?_
  · rw [map_smul, frame_eval_on_extension_eq hM, Nat.cast_pow]
  · rw [vector_to_function, smul_comm]
    exact (general_bound_g_plus_2 hM (κ.1 ∘ E)).bound_predicate_pow_M hM _

end bounded_height_framework.gaussian_theta_transformations.additive_pair_structure
