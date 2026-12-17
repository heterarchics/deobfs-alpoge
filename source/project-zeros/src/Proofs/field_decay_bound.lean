module

public import Proofs.field_element_sum_identity
public import Proofs.uniform_power_bound
public import Proofs.filtration_approximation
public import Proofs.weight_subadditivity_bound
public import Proofs.symmetric_approximation_bound
public import Proofs.norm_recurrence_modular_split
public import Proofs.filtration_error_terms

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.field_element_decay_and_sum_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem private_field_element_property {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) (j : Fin F.S.r) : E.good_norm_condition F.m' F.r (F.S.N j) := by
  have hj := j.isLt
  have hr := F.r_eq
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero
  have one_le_upsilon_2 : 1 ≤ E.Υ := Nat.one_le_pow _ _ hP0
  have h_r_bound_le_qy : (1 : ℝ) ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.gaussian_sum_one_dim_bound
      rw [h, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast E.sc.ω.prime_lower_bound_2 P hP
    linarith [(E.sc.scaled_component_has P hP).2]
  have term_cyqaoq : F.S.N F.r ≤ F.S.N j := by
    unfold modular_action_structure.modular_frame_parameters.parameter_structure_modular_frame_parameters.N
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by rw [F.theta_projection_eigenvalue]; exact hP0) ?_)
    have : F.S.r - F.r ≤ F.S.r - (j : ℕ) := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _
  have hU := F.upper_monotone_in_level
  have h_u_at_least_100 := F.U_at_least_100
  have h_t_2 : (1 : ℝ) ≤ (E.P : ℝ) ^ F.r := one_le_pow₀ (by exact_mod_cast hP0)
  have eval_option_bound : (1 : ℝ) ≤ E.sc.Y ^ F.m' := one_le_pow₀ h_r_bound_le_qy
  have upsilon_sq_pos : (0 : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by positivity
  have h_param_bound_7 : (F.S.frame_determinant_bounded : ℝ) ≤ F.S.N j := by
    have h1 : F.S.frame_determinant_bounded ≤ E.Υ * F.S.frame_determinant_bounded := Nat.le_mul_of_pos_left _ one_le_upsilon_2
    exact_mod_cast h1.trans (hU.trans term_cyqaoq)
  have h_det_norm_lower_bound : E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 ≤ F.S.N j := h_u_at_least_100.trans h_param_bound_7
  refine ⟨?_, ?_, (F.side j (by omega)).2.2⟩
  · calc E.sc.Y ^ F.m' * (E.Υ : ℝ) ^ 2 = E.sc.Y ^ F.m' * 1 * (E.Υ : ℝ) ^ 2 := by ring
      _ ≤ E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_t_2 (by linarith)) upsilon_sq_pos
      _ ≤ F.S.N j := h_det_norm_lower_bound
  · have : ((E.P ^ F.r * E.Υ ^ 2 : ℕ) : ℝ) ≤ F.S.N j := by
      push_cast
      calc (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 = 1 * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by ring
        _ ≤ E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right eval_option_bound (by positivity)) upsilon_sq_pos
        _ ≤ F.S.N j := h_det_norm_lower_bound
    exact_mod_cast this

theorem main_inequality_decay (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.filtration_data_diophantine_approximation_main_10,
    E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) → inner_product_form (E.S.residual_map (u₀ F)) (E.S.residual_map (def_field_element_decay_and_sum_identities F)) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨κ, scalar_multiple_of_set_sequence, hT⟩ := uniform_exponent_and_approximation_bounds.existence_of_uniform_exponent_bound (L := L)
  obtain ⟨k₁, c_in_o, hO⟩ := main_approximation_theorem_diophantine_approximation_main_10 (L := L) (κ + 1) k
  obtain ⟨nat_matrix_to_real, hR⟩ := uniform_exponent_and_approximation_bounds.exists_uniform_bound_for_all_powers (L := L) hH k₁
  obtain ⟨cH, obtain_destructured⟩ := uniform_exponent_and_approximation_bounds.exists_good_approximation (L := L)
  refine ⟨0, max (max scalar_multiple_of_set_sequence c_in_o) (max nat_matrix_to_real cH), fun E hE F _ => ?_⟩
  have h_e_le_t : E.valid_encoding_structure_conditional_midpoint_protocol scalar_multiple_of_set_sequence := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_existence_4 : E.valid_encoding_structure_conditional_midpoint_protocol c_in_o := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_taylor_eq : E.valid_encoding_structure_conditional_midpoint_protocol nat_matrix_to_real := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have morphism_point : E.valid_encoding_structure_conditional_midpoint_protocol cH := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hTi, hN, h_intro_var_23⟩ := hT E h_e_le_t F
  obtain ⟨Ê, h_etah_prop, h_box_reduction⟩ := obtain_destructured E morphism_point F
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
  have h_m_le_z_2 : (F.m' : ℝ) ≤ E.Z := F.m_le_z_2
  have h_lin_indep_3 : (F.r : ℝ) ≤ E.Z := le_trans (by exact_mod_cast F.r_le) h_m_le_z_2
  have hcard : (Fintype.card (Fin F.S.r) : ℝ) ≤ E.Z ^ (κ + 1) := by
    rw [Fintype.card_fin, F.r_eq]
    exact h_lin_indep_3.trans (le_self_pow₀ jac_det_field (Nat.succ_ne_zero κ))
  have h_cubic_identity_2 : (F.r : ℝ) ≤ E.Z ^ 3 := h_lin_indep_3.trans (le_self_pow₀ jac_det_field (by norm_num))
  have hN' : norm_from_origin (def_field_element_decay_and_sum_identities F) ≤ E.Z ^ (κ + 1) := hN.trans (pow_le_pow_right₀ jac_det_field (Nat.le_succ κ))
  have unit_factorization_2 : ∀ j : Fin F.S.r, E.parameter_size_constraints_complexity_degree_bounds F.m' (F.e j) (F.S.N j) := fun j =>
    ⟨le_trans F.m_ge_one F.m_leq_D_n, F.m_le_sc_n, h_m_le_z_2, filtration_truncation.spectral_index_splitting.filtration_error_term_satisfies_bounded_automorphism_family F j,
      F.adm j (by have := j.isLt; have := F.r_eq; omega)⟩
  have left_kernel_of_one_minus_eps : E.family_independence (fun j : Fin F.S.r => F.X.X' j) := uniform_random_variable.fst_2 (F.X.measurable_split_coordinates F.S.r le_rfl)
  exact hO E h_existence_4 F.m' F.r (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j) Ê
    (fun ω (j : Fin F.S.r) => corrected_difference_map F j ω) (def_field_element_decay_and_sum_identities F) hcard h_m_le_z_2 h_cubic_identity_2 unit_factorization_2 (fun j => hR E h_taylor_eq F j) (private_field_element_property F) left_kernel_of_one_minus_eps h_etah_prop h_box_reduction
    hTi hN' h_intro_var_23

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.field_element_decay_and_sum_identities

end
