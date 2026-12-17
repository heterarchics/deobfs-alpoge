module

public import Proofs.quadratic_form_diophantine_ineq
public import Proofs.power_ratio_indicator_bilinear
public import Proofs.bilinear_form_bounds
public import Proofs.diophantine_approx_bound_4
public import Proofs.eisenstein_approximation
public import Proofs.energy_residual_bounds
public import Proofs.lattice_param_constraints
public import Proofs.lipschitz_approximation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open lipschitz_approximation construction_parameters_structure

theorem sieve_difference_bound_diophantine_approximation_main_10 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.Y (E.map_to_X_via_action F.p) - E.S.b F.Y_sum_component (E.map_to_X_via_action F.p) ≤
        E.S.b F.Y_main (E.map_to_X_via_action (E.ℛ.sieve_map_definition F.sigma_r_V F.q F.X)) + E.g.β * (E.Z ^ k)⁻¹ := by
  exact s_b_difference_bound

set_option maxHeartbeats 800000 in
theorem sieve_lower_bound_main_term (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure,
    E.Z ^ (2 * k + 20) ≤ F.M → (F.M : ℝ) ≤ E.Z ^ (2 * k + 21) →
      E.S.b F.Y_main (E.S.base_point (E.weighted_sum_motive F.σ F.r F.X)) -
          (Real.sqrt E.N₁)⁻¹ * norm_from_origin F.Y_main * norm_from_origin (E.weighted_sum_motive F.σ F.r F.X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.Y_main (E.map_to_X_via_action (E.ℛ.sieve_map_definition F.sigma_r_V F.q F.X)) := by
  intro k
  obtain ⟨c1, h1⟩ := sieve_difference_bound_diophantine_approximation_main_10 hH (2 * k + 21) (k + 3)
  obtain ⟨c2, h2⟩ := quadratic_form_inequality_diophantine_approximation_main_10 hH (2 * k + 21) (k + 3)
  obtain ⟨matrix_divisibility_implies_subspace_preservation, h3⟩ := upper_bound_on_bilinear_form hH (2 * k + 21) (k + 3)
  obtain ⟨four_element_fin_vector, h4⟩ := mk_X_from_element hH (k + 3)
  obtain ⟨linear_bound_coefficient, h5⟩ := approximation_existence_lipschitz_approximation hH (2 * k + 21) (3 * k + 26)
  obtain ⟨secondary_classification_result, z_sub_x_ne_zero⟩ := variance_bound_diophantine_approximation_main_10 hH (2 * k + 21) (2 * k + 18)
  obtain ⟨combined_symplectic_specialization_result, h_sub_ne_zero⟩ := option_indexed_sieve.all_properties_simultaneously (L := L)
  obtain ⟨weight_bound_via_dp_holds, eval_sum_result⟩ := exists_uniform_residual_bound (L := L)
  obtain ⟨parameter_growth_conditions_hold, hd_one_one⟩ := exists_multi_dimensional_residual_bound (L := L) (2 * k + 21)
  refine ⟨c1 + c2 + matrix_divisibility_implies_subspace_preservation + four_element_fin_vector + linear_bound_coefficient + secondary_classification_result + combined_symplectic_specialization_result + weight_bound_via_dp_holds + parameter_growth_conditions_hold, fun E hE F hM1 hM2 => ?_⟩
  have hO : ∀ c', c' ≤ c1 + c2 + matrix_divisibility_implies_subspace_preservation + four_element_fin_vector + linear_bound_coefficient + secondary_classification_result + combined_symplectic_specialization_result + weight_bound_via_dp_holds + parameter_growth_conditions_hold → E.valid_encoding_structure_conditional_midpoint_protocol c' := fun c' h => hE.mono h
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have h_div : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := h_div.ne'
  have h_set_eq_2 : ∀ n : ℕ, 0 < E.Z ^ n := fun n => pow_pos h_div n
  have h_char_eval : ∀ n : ℕ, 0 < (E.Z ^ n)⁻¹ := fun n => inv_pos.2 (h_set_eq_2 n)
  have hβ : 0 < E.g.β := E.g.beta_pos_x
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ h_div).le
  have he0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := (mul_pos hβ (h_char_eval k)).le
  have omega1_relation : (0 : ℝ) < F.M := by have := F.one_le_m_plus_one; positivity
  have mul_vec_eq_zero : (F.M : ℝ) ≤ E.Z ^ (2 * k + 21) := hM2
  obtain ⟨hX, hXs, -⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := F.X) (E' := fun ω k => F.is_bounded_element_bounded_integer_matrix_constructions k ω)).1 F.unit_interval_measure
  obtain ⟨four_k_eq, -⟩ := (indep_pi_iff (E := F.is_bounded_element_bounded_integer_matrix_constructions)).1 hXs
  obtain ⟨successor_x, h_successor, -, -, lattice_relation_polynomial_family⟩ := h_sub_ne_zero E (hO combined_symplectic_specialization_result (by omega)) F
  have h_dist : norm_from_origin F.Y_main ≤ E.Z :=
    lipschitz_approximation.square_le_implies_le (norm_nonneg_normed_cone_structure_3 _) h_div.le (eval_sum_result E (hO weight_bound_via_dp_holds (by omega)) F.m F.q F.y F.X successor_x hX)
  have busemann_bound : F.count_ones ^ 2 ≤ E.Z ^ 2 := eval_sum_result E (hO weight_bound_via_dp_holds (by omega)) F.m F.q F.c F.X lattice_relation_polynomial_family hX
  have unique_derivation_implies_homogeneous_irreducibility : norm_from_origin F.Y_sum_component ≤ E.Z ^ (2 * k + 22) := by
    have h := hd_one_one E (hO parameter_growth_conditions_hold (by omega)) (ν := Fin F.M) F.m (fun _ => F.y) (fun _ => F.q₁) F.is_bounded_element_bounded_integer_matrix_constructions
      (by simpa using mul_vec_eq_zero) (fun _ => h_successor) four_k_eq
    rw [show 2 * k + 21 + 1 = 2 * k + 22 by ring] at h
    exact h
  obtain ⟨hD, bound_result⟩ := h5 E (hO linear_bound_coefficient (by omega)) F mul_vec_eq_zero
  have hV : ((E.Z ^ (k + 9))⁻¹) ^ 2 = (E.Z ^ (2 * k + 18))⁻¹ := by rw [inv_pow, ← pow_mul]; ring_nf
  have hZ2 : E.Z ^ 2 * (E.Z ^ (2 * k + 20))⁻¹ = (E.Z ^ (2 * k + 18))⁻¹ := by
    rw [show E.Z ^ (2 * k + 20) = E.Z ^ (2 * k + 18) * E.Z ^ 2 by ring]; field_simp
  have h_count_ones_bound_2 : F.count_ones ^ 2 / F.M ≤ (E.Z ^ (2 * k + 18))⁻¹ := by
    rw [div_eq_mul_inv, ← hZ2]
    exact mul_le_mul busemann_bound (inv_anti₀ (h_set_eq_2 _) hM1) (inv_nonneg.2 omega1_relation.le) (sq_nonneg _)
  have denominator_bound := z_sub_x_ne_zero E (hO secondary_classification_result (by omega)) F mul_vec_eq_zero
  have index_membership : norm_from_origin F.C_normalized ≤ 2 * (E.Z ^ (k + 9))⁻¹ := by
    refine lipschitz_approximation.square_le_implies_le (norm_nonneg_normed_cone_structure_3 _) (mul_pos two_pos (h_char_eval _)).le ?_
    rw [mul_pow, hV]
    nlinarith [h_char_eval (2 * k + 18)]
  have h_valuation_bound_8 : (E.A : ℝ) * norm_from_origin F.C_normalized ≤ E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
    calc (E.A : ℝ) * norm_from_origin F.C_normalized ≤ (E.g.β * E.Z) * (2 * (E.Z ^ (k + 9))⁻¹) := by
          rw [hA]; exact mul_le_mul_of_nonneg_left index_membership (mul_pos hβ h_div).le
      _ = E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
          rw [show E.Z ^ (k + 9) = E.Z ^ k * E.Z ^ 8 * E.Z by ring]; field_simp <;> ring
  have h_one_le_pow_2 : E.g.β * (E.Z ^ (k + 3))⁻¹ = E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹ := by
    rw [show E.Z ^ (k + 3) = E.Z ^ k * E.Z ^ 3 by ring, mul_inv]; ring
  have h_finrank_le_2 : E.g.β * (E.Z ^ (3 * k + 26))⁻¹ = E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ (2 * k + 26))⁻¹ := by
    rw [show E.Z ^ (3 * k + 26) = E.Z ^ k * E.Z ^ (2 * k + 26) by ring, mul_inv]; ring
  rw [h_finrank_le_2] at hD
  have h_dist_uniform_avg : dist F.stab_preserved_under (E.map_to_X_via_action F.p) ≤
      E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ (2 * k + 26))⁻¹ + E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
    have h := dist_triangle F.stab_preserved_under F.x' (E.map_to_X_via_action F.p)
    have h' := F.point_image_distance_bound
    linarith
  have lub_is_zero : E.S.lub_value (E.map_to_X_via_action F.p) = 0 := image_lies_in_kernel _
  have h_lub_zero : E.S.lub_value F.x' = 0 := image_lies_in_kernel _
  have lub_value_zero : E.S.lub_value (E.map_to_X_via_action (E.ℛ.sieve_map_definition F.constant_sigma_r F.q F.X)) = 0 := image_lies_in_kernel _
  have lub_scale_zero : E.S.lub_value (E.S.base_point (E.weighted_sum_motive F.σ F.r F.X)) = 0 :=
    (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (E.weighted_sum_motive F.σ F.r F.X) (E.weighted_sum_motive F.σ F.r F.X)).2.1
  have existence_special_eigenvector : dist (E.map_to_X_via_action (E.ℛ.sieve_map_definition F.constant_sigma_r F.q F.X)) (E.S.base_point (E.weighted_sum_motive F.σ F.r F.X)) ≤
      (Real.sqrt E.N₁)⁻¹ * norm_from_origin (E.weighted_sum_motive F.σ F.r F.X) + E.g.β * (E.Z ^ (k + 3))⁻¹ :=
    h4 E (hO four_element_fin_vector (by omega)) F.m F.r F.q F.σ F.X F.m_ge_one F.r_le F.m_le_z F.m_le_n F.sigma_antitone F.filtration_bound F.flow_inv_invariant
      F.sigma_gap_bound F.sigma_decay_bound F.adm F.side F.q_satisfies_weight_condition hX
  have ha := (le_abs_self _).trans (lipschitz_approximation.b_lipschitz F.Y_main lub_scale_zero lub_value_zero)
  have valuation_subring_matrix_transfer : norm_from_origin F.Y_main * dist (E.S.base_point (E.weighted_sum_motive F.σ F.r F.X)) (E.map_to_X_via_action (E.ℛ.sieve_map_definition F.constant_sigma_r F.q F.X)) ≤
      norm_from_origin F.Y_main * ((Real.sqrt E.N₁)⁻¹ * norm_from_origin (E.weighted_sum_motive F.σ F.r F.X) + E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) := by
    rw [← h_one_le_pow_2, dist_comm]; exact mul_le_mul_of_nonneg_left existence_special_eigenvector (norm_nonneg_normed_cone_structure_3 _)
  have ideal_restriction_norm_bound : ∀ j, E.S.b F.Y_main (E.map_to_X_via_action (E.ℛ.sieve_map_definition F.constant_sigma_r F.q F.X)) + (E.A : ℝ) * norm_from_origin F.Y_sum_component ^ 2 -
      E.g.β * (E.Z ^ (k + 3))⁻¹ ≤ E.S.b F.Y (F.S_k j) := fun j => h2 E (hO c2 (by omega)) F mul_vec_eq_zero j
  haveI : Nonempty E.S.pair_equiv_fin_mul.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X := ⟨E.S.base_point 0⟩
  have hw1 : ∑ _j : Fin F.M, ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ omega1_relation.ne'
  have left_kernel_of_one_minus_eps := modular_action_structure.convex_average_bounds.convexity_inequality_bregman_convex_average_bounds E.S.pair_equiv_fin_mul F.Y Finset.univ
    (fun _ => ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹) F.S_k (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) hw1
  have hb : E.S.b F.Y_main (E.map_to_X_via_action (E.ℛ.sieve_map_definition F.constant_sigma_r F.q F.X)) + (E.A : ℝ) * norm_from_origin F.Y_sum_component ^ 2 -
      E.g.β * (E.Z ^ (k + 3))⁻¹ ≤ E.S.b F.Y F.stab_preserved_under := by
    refine le_trans ?_ left_kernel_of_one_minus_eps
    calc _ = ∑ _j : Fin F.M, ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹ *
          (E.S.b F.Y_main (E.map_to_X_via_action (E.ℛ.sieve_map_definition F.constant_sigma_r F.q F.X)) + (E.A : ℝ) * norm_from_origin F.Y_sum_component ^ 2 -
            E.g.β * (E.Z ^ (k + 3))⁻¹) := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (ideal_restriction_norm_bound j) (inv_nonneg.2 (Nat.cast_nonneg _))
  have hc3 := (le_abs_self _).trans (F.b_function_lipschitz bound_result lub_is_zero)
  have term_zasiob := (le_abs_self _).trans (lipschitz_approximation.b_lipschitz F.Y_sum_component bound_result h_lub_zero)
  have h_e_sq_le_iterate := h3 E (hO matrix_divisibility_implies_subspace_preservation (by omega)) F mul_vec_eq_zero
  have term_rrxiez := h1 E (hO c1 (by omega)) F mul_vec_eq_zero
  have local_invariant_smooth : norm_from_origin F.Y_main * (E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) ≤ E.Z * (E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) :=
    mul_le_mul_of_nonneg_right h_dist (mul_nonneg he0 (h_char_eval 3).le)
  have lie_adjoint_and_bilinear_forms := mul_le_mul h_dist h_dist_uniform_avg dist_nonneg h_div.le
  have gaussian_sum_period_domain := mul_le_mul unique_derivation_implies_homogeneous_irreducibility hD dist_nonneg (h_set_eq_2 _).le
  have n1 : E.Z * (E.Z ^ 3)⁻¹ = (E.Z ^ 2)⁻¹ := by field_simp <;> ring
  have composite_ceil : E.Z * (E.Z ^ (2 * k + 26))⁻¹ ≤ (E.Z ^ 2)⁻¹ :=
    (mul_le_mul_of_nonneg_left (lipschitz_approximation.inv_power_antitone jac_det_field (by omega : 3 ≤ 2 * k + 26)) h_div.le).trans n1.le
  have degree_triple : E.Z * (E.Z ^ 8)⁻¹ ≤ (E.Z ^ 2)⁻¹ :=
    (mul_le_mul_of_nonneg_left (lipschitz_approximation.inv_power_antitone jac_det_field (by norm_num : 3 ≤ 8)) h_div.le).trans n1.le
  have square_cubic_bound : E.Z ^ (2 * k + 22) * (E.Z ^ (2 * k + 26))⁻¹ ≤ (E.Z ^ 2)⁻¹ := by
    rw [show E.Z ^ (2 * k + 26) = E.Z ^ (2 * k + 22) * E.Z ^ 4 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (h_set_eq_2 _).ne', one_mul]
    exact lipschitz_approximation.inv_power_antitone jac_det_field (by norm_num)
  have triple_product_cubic_bound : (E.Z ^ 3)⁻¹ ≤ (E.Z ^ 2)⁻¹ := lipschitz_approximation.inv_power_antitone jac_det_field (by norm_num)
  have h_iterate_lower_bound_2 : (E.Z ^ 2)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
  have product_manifold_block_decomposition := mul_le_mul_of_nonneg_left n1.le he0
  have matrix_auxiliary_linear_relation_existence := mul_le_mul_of_nonneg_left composite_ceil he0
  have bounded_rational_combination := mul_le_mul_of_nonneg_left degree_triple he0
  have wirtinger_coefficients := mul_le_mul_of_nonneg_left square_cubic_bound he0
  have pullback_positivity_and_local_frame_existence := mul_le_mul_of_nonneg_left triple_product_cubic_bound he0
  have polynomial_height_bounds_2 := mul_le_mul_of_nonneg_left h_iterate_lower_bound_2 he0
  linarith [ha, hb, hc3, term_zasiob, h_e_sq_le_iterate, term_rrxiez, valuation_subring_matrix_transfer, lie_adjoint_and_bilinear_forms, gaussian_sum_period_domain, local_invariant_smooth, product_manifold_block_decomposition, matrix_auxiliary_linear_relation_existence, bounded_rational_combination, wirtinger_coefficients, pullback_positivity_and_local_frame_existence, polynomial_height_bounds_2, h_one_le_pow_2]

end spectral_character_approximation.main_structure_spectral_character_approximation

end
