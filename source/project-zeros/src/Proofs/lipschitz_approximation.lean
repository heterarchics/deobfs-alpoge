module

public import Proofs.power_ratio_indicator_bilinear
public import Proofs.bilinear_form_bounds
public import Proofs.energy_residual_bounds
public import Proofs.barycenter_distance_bound
public import Proofs.lipschitz_distance_bounds
public import Proofs.spectral_character_approximation
public import Proofs.lattice_step_functions
public import Proofs.normed_cone_structure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace lipschitz_approximation

theorem b_lipschitz {E : main_structure_spectral_character_approximation L} (y : E.w.W.M.F) {n n' : E.S.X} (hn : E.S.lub_value n = 0) (hn' : E.S.lub_value n' = 0) :
    |E.S.b y n - E.S.b y n'| ≤ norm_from_origin y * dist n n' := by
  have hz : ((0 : ℝ≥0) • y) = 0 := by
    have h := norm_smul_nnreal (0 : ℝ≥0) y
    rw [NNReal.coe_zero, zero_mul] at h
    have h' : dist ((0 : ℝ≥0) • y) 0 = 0 := h
    exact dist_eq_zero.1 h'
  have hb : ∀ m : E.S.X, E.S.b ((0 : ℝ≥0) • y) m = 0 := fun m => by
    have h := E.S.pair_equiv_fin_mul.b_scales_linearly (0 : ℝ≥0) 0 y m
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, NNReal.coe_zero, zero_mul] at h
    exact h
  have h := (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound y ((0 : ℝ≥0) • y)).2.2.2.2 n n' hn hn'
  have h2 : dist y.is_rat_of ((0 : ℝ≥0) • y).is_rat_of ≤ norm_from_origin y := by
    refine (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist E.S.pair_equiv_fin_mul.sub_unit_trivial _ _).trans (le_of_eq ?_)
    rw [hz]; rfl
  calc |E.S.b y n - E.S.b y n'|
        = |(E.S.b y n - E.S.b ((0 : ℝ≥0) • y) n) - (E.S.b y n' - E.S.b ((0 : ℝ≥0) • y) n')| := by
          rw [hb n, hb n', sub_zero, sub_zero]
    _ ≤ dist y.is_rat_of ((0 : ℝ≥0) • y).is_rat_of * dist n n' := h
    _ ≤ norm_from_origin y * dist n n' := mul_le_mul_of_nonneg_right h2 dist_nonneg

theorem le_R {E : main_structure_spectral_character_approximation L} (w : E.w.W.M.F) : norm_from_origin w.is_rat_of ≤ norm_from_origin w := by
  have h2 := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp (by rw [finite_strict_complete_distance.val_eq_M_val]; exact E.w.W.mass) w
  have h3 := norm_nonneg_normed_cone_structure_3 w.is_rat_of
  have h4 := norm_nonneg_normed_cone_structure_3 w
  nlinarith [sq_nonneg w.step_mean]

theorem inv_power_antitone {Z : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 1 ≤ Z) {a b : ℕ} (h : a ≤ b) : (Z ^ b)⁻¹ ≤ (Z ^ a)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ one_point_weighted_sum_probabilistic_independence_bounds h)

theorem square_le_implies_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

open construction_parameters_structure in
theorem approximation_existence_lipschitz_approximation (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ K : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure,
    (F.M : ℝ) ≤ E.Z ^ κ → dist F.stab_preserved_under F.x' ≤ E.g.β * (E.Z ^ K)⁻¹ ∧ E.S.lub_value F.stab_preserved_under = 0 := by
  intro κ K
  obtain ⟨linear_bound_coefficient, h5⟩ := lower_bound_on_bilinear_form_diophantine_approximation_main_10 hH κ (2 * K + 3)
  obtain ⟨main_result_9, reduction_coordinate_height_dichotomy⟩ := approximation_bound_diophantine_approximation_main_10_3 hH (κ + 2) (2 * K + 3)
  obtain ⟨main_classification_result, h7⟩ := distance_squared_bound_with_polynomial_error hH κ (2 * K + 3)
  obtain ⟨secondary_classification_result, z_sub_x_ne_zero⟩ := variance_bound_diophantine_approximation_main_10 hH κ (2 * K + 3)
  obtain ⟨combined_symplectic_specialization_result, h_sub_ne_zero⟩ := option_indexed_sieve.all_properties_simultaneously (L := L)
  obtain ⟨weight_bound_via_dp_holds, eval_sum_result⟩ := exists_uniform_residual_bound (L := L)
  obtain ⟨parameter_growth_conditions_hold, hd_one_one⟩ := exists_multi_dimensional_residual_bound (L := L) κ
  refine ⟨linear_bound_coefficient + main_result_9 + main_classification_result + secondary_classification_result + combined_symplectic_specialization_result + weight_bound_via_dp_holds + parameter_growth_conditions_hold, fun E hE F mul_vec_eq_zero => ?_⟩
  have hO : ∀ c', c' ≤ linear_bound_coefficient + main_result_9 + main_classification_result + secondary_classification_result + combined_symplectic_specialization_result + weight_bound_via_dp_holds + parameter_growth_conditions_hold → E.valid_encoding_structure_conditional_midpoint_protocol c' := fun c' h => hE.mono h
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have h_div : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := h_div.ne'
  have h_set_eq_2 : ∀ n : ℕ, 0 < E.Z ^ n := fun n => pow_pos h_div n
  have hβ : 0 < E.g.β := E.g.beta_pos_x
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ h_div).le
  have h_m_ge_one : (1 : ℝ) ≤ F.M := by exact_mod_cast F.one_le_m_plus_one
  have h_fm_bound : (F.M : ℝ) ≤ E.Z ^ (κ + 2) := mul_vec_eq_zero.trans (pow_le_pow_right₀ jac_det_field (by omega))
  obtain ⟨hX, hXs, -⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := F.X) (E' := fun ω k => F.is_bounded_element_bounded_integer_matrix_constructions k ω)).1 F.unit_interval_measure
  obtain ⟨four_k_eq, -⟩ := (indep_pi_iff (E := F.is_bounded_element_bounded_integer_matrix_constructions)).1 hXs
  obtain ⟨-, -, equivariant_cancellation, h_lattice_relation, lattice_relation_polynomial_family⟩ := h_sub_ne_zero E (hO combined_symplectic_specialization_result (by omega)) F
  have h_log_height_bound : norm_from_origin (E.ℛ.sieve_map_definition F.sigma_r_V F.q F.X) ≤ E.Z :=
    square_le_implies_le (norm_nonneg_normed_cone_structure_3 _) h_div.le (eval_sum_result E (hO weight_bound_via_dp_holds (by omega)) F.m F.q F.sigma_r_V F.X equivariant_cancellation hX)
  have busemann_bound : F.count_ones ^ 2 ≤ E.Z ^ 2 := eval_sum_result E (hO weight_bound_via_dp_holds (by omega)) F.m F.q F.c F.X lattice_relation_polynomial_family hX
  have hsS : norm_from_origin (span_of_finset_pairwise Finset.univ fun j => E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) ≤ E.Z ^ (κ + 1) :=
    hd_one_one E (hO parameter_growth_conditions_hold (by omega)) (ν := Fin F.M) F.m (fun _ => F.s) (fun _ => F.q₁) F.is_bounded_element_bounded_integer_matrix_constructions
      (by simpa using mul_vec_eq_zero) (fun _ => h_lattice_relation) four_k_eq
  have hδ : 0 < (E.Z ^ (2 * K + 3))⁻¹ := inv_pos.2 (h_set_eq_2 _)
  have hδ1 : (E.Z ^ (2 * K + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ jac_det_field)
  have hρ : F.count_ones_squared_times_one_minus_inverse_m ≤ F.count_ones ^ 2 := by
    have h0 : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
    show F.count_ones ^ 2 * (1 - (F.M : ℝ)⁻¹) ≤ F.count_ones ^ 2
    nlinarith [mul_nonneg (sq_nonneg F.count_ones) h0]
  have h_dist_sq_bound_2 : ∀ j, dist (F.indexed_c j) F.C_normalized ^ 2 ≤ F.count_ones_squared_times_one_minus_inverse_m + (E.Z ^ (2 * K + 3))⁻¹ :=
    fun j => h7 E (hO main_classification_result (by omega)) F mul_vec_eq_zero j
  have hc : ∀ j, dist (F.indexed_c j) F.C_normalized ≤ Real.sqrt (F.count_ones_squared_times_one_minus_inverse_m + (E.Z ^ (2 * K + 3))⁻¹) :=
    fun j => (le_abs_self _).trans (Real.abs_le_sqrt (h_dist_sq_bound_2 j))
  have denominator_bound : norm_from_origin F.C_normalized ^ 2 ≤ F.count_ones ^ 2 / F.M + (E.Z ^ (2 * K + 3))⁻¹ := z_sub_x_ne_zero E (hO secondary_classification_result (by omega)) F mul_vec_eq_zero
  have h_count_ones_bound_2 : F.count_ones ^ 2 / F.M ≤ E.Z ^ 2 := (div_le_self (sq_nonneg _) h_m_ge_one).trans busemann_bound
  have h_norm_bound_7 : norm_from_origin F.C_normalized ≤ E.Z + 1 := square_le_implies_le (norm_nonneg_normed_cone_structure_3 _) (by linarith) (by nlinarith)
  have dist_valuation_subgroup : ∀ j, dist (F.indexed_c j) F.C_normalized ≤ E.Z + 1 := fun j =>
    square_le_implies_le dist_nonneg (by linarith) (by nlinarith [h_dist_sq_bound_2 j])
  have hxo : ∀ j, dist (F.S_k j) filtration_data_field_galois_approximation.o ≤ E.A * E.Z ^ (κ + 2) := fun j => by
    have hb1 : norm_from_origin (F.p ⊞₂ F.indexed_c j) ≤ norm_from_origin F.p + norm_from_origin (F.indexed_c j) := by
      have h := op_lipschitz F.p (F.indexed_c j) 0 0
      rw [op_zero_right] at h
      exact h
    have hp : norm_from_origin F.p ≤ norm_from_origin (E.ℛ.sieve_map_definition F.sigma_r_V F.q F.X) + norm_from_origin (span_of_finset_pairwise Finset.univ fun j => E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) := by
      have h := op_lipschitz (E.ℛ.sieve_map_definition F.sigma_r_V F.q F.X) (span_of_finset_pairwise Finset.univ fun j => E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) 0 0
      rw [op_zero_right] at h
      exact h
    have h_pair_elim : norm_from_origin (F.indexed_c j) ≤ dist (F.indexed_c j) F.C_normalized + norm_from_origin F.C_normalized := dist_triangle _ _ _
    have house_pow_le_pow_house : E.Z ≤ E.Z ^ (κ + 1) := le_self_pow₀ jac_det_field (by omega)
    have hpow2 : E.Z ^ (κ + 2) = E.Z * E.Z ^ (κ + 1) := by ring
    have hw : norm_from_origin (F.p ⊞₂ F.indexed_c j) ≤ E.Z ^ (κ + 2) := by
      rw [hpow2]
      nlinarith [dist_valuation_subgroup j, mul_le_mul_of_nonneg_right one_point_weighted_sum_probabilistic_independence_bounds (h_set_eq_2 (κ + 1)).le]
    calc dist (F.S_k j) filtration_data_field_galois_approximation.o = norm_from_origin (E.A • (F.p ⊞₂ F.indexed_c j)).is_rat_of :=
          E.S.pair_equiv_fin_mul.dist_projection_to_origin_eq_norm (E.A • (F.p ⊞₂ F.indexed_c j))
      _ = E.A * norm_from_origin (F.p ⊞₂ F.indexed_c j).is_rat_of := by rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, norm_smul_nnreal]
      _ ≤ E.A * norm_from_origin (F.p ⊞₂ F.indexed_c j) := mul_le_mul_of_nonneg_left (le_R _) E.A.2
      _ ≤ E.A * E.Z ^ (κ + 2) := mul_le_mul_of_nonneg_left hw E.A.2
  haveI : Nonempty E.S.pair_equiv_fin_mul.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X := ⟨E.S.base_point 0⟩
  have hR : 0 ≤ (E.A : ℝ) * E.Z ^ (κ + 2) := mul_nonneg E.A.2 (h_set_eq_2 _).le
  have hs : (Finset.univ : Finset (Fin F.M)).Nonempty := ⟨⟨0, F.one_le_m_plus_one⟩, Finset.mem_univ _⟩
  have hxK : ∀ j, F.S_k j ∈ {n ∈ E.S.pair_equiv_fin_mul.B | E.S.pair_equiv_fin_mul.lub_value n = 0} ∩
      Metric.closedBall filtration_data_field_galois_approximation.o ((E.A : ℝ) * E.Z ^ (κ + 2)) :=
    fun j => ⟨⟨E.S.pair_equiv_fin_mul.g_maps_into_B _, image_lies_in_kernel _⟩, Metric.mem_closedBall.2 (hxo j)⟩
  have hKc := E.S.pair_equiv_fin_mul.level_set_zero_is_nonempty.convex_inter (modular_action_structure.convex_average_bounds.closed_ball_is_closed filtration_data_field_galois_approximation.o hR)
    ⟨F.S_k ⟨0, F.one_le_m_plus_one⟩, hxK _⟩
  have scaled_eval_bound_2 := modular_action_structure.convex_average_bounds.uniform_average_in_convex_set hKc hs (fun j _ => hxK j)
  have bound_result : E.S.lub_value F.stab_preserved_under = 0 := scaled_eval_bound_2.1.2
  have uniform_avg_bound : dist F.stab_preserved_under filtration_data_field_galois_approximation.o ≤ E.A * E.Z ^ (κ + 2) := Metric.mem_closedBall.1 scaled_eval_bound_2.2
  have h_last_component_35 := reduction_coordinate_height_dichotomy E (hO main_result_9 (by omega)) F h_fm_bound F.stab_preserved_under bound_result uniform_avg_bound
  have h_sieve_weight_2 : ∑ j, (E.S.b (F.indexed_c j) F.stab_preserved_under - E.S.b F.C_normalized F.stab_preserved_under) ≤
      (F.M : ℝ) * (E.g.β * (E.Z ^ (2 * K + 3))⁻¹) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, F.bilinear_form_scaling_identity_construction_and_lipschitz_estimates F.stab_preserved_under,
      ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have h_delta_4 : 0 ≤ E.g.β * (E.Z ^ (2 * K + 3))⁻¹ := (mul_pos hβ hδ).le
    nlinarith [mul_le_mul_of_nonneg_right h_m_ge_one h_delta_4]
  have h_height_ineq : ∀ j, (E.A : ℝ) * F.count_ones_squared_times_one_minus_inverse_m - E.g.β * (E.Z ^ (2 * K + 3))⁻¹ ≤
      E.S.b (F.indexed_c j) (F.S_k j) - E.S.b F.C_normalized (F.S_k j) := fun j => h5 E (hO linear_bound_coefficient (by omega)) F mul_vec_eq_zero j
  have local_cont_diff_congruence_2 := F.dist_sq_bound_from_approximation hδ (mul_pos hβ hδ).le hc h_sieve_weight_2 h_height_ineq
  have hW : (E.Z ^ (2 * K + 3))⁻¹ * E.Z ^ 3 = ((E.Z ^ K)⁻¹) ^ 2 := by
    rw [show 2 * K + 3 = K * 2 + 3 by ring, pow_add, pow_mul]
    field_simp
  have coefficients_realizable_as_mvpolynomials : 3 * E.Z ^ 2 + 4 * E.Z ≤ E.Z ^ 3 := by nlinarith
  refine ⟨square_le_implies_le dist_nonneg (mul_pos hβ (inv_pos.2 (h_set_eq_2 K))).le (local_cont_diff_congruence_2.trans ?_), bound_result⟩
  calc 3 * (E.A : ℝ) ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ + 4 * E.A * (E.g.β * (E.Z ^ (2 * K + 3))⁻¹)
        = E.g.β ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ * (3 * E.Z ^ 2 + 4 * E.Z) := by rw [hA]; ring
    _ ≤ E.g.β ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ * E.Z ^ 3 :=
        mul_le_mul_of_nonneg_left coefficients_realizable_as_mvpolynomials (mul_nonneg (sq_nonneg _) hδ.le)
    _ = (E.g.β * (E.Z ^ K)⁻¹) ^ 2 := by rw [mul_assoc, hW]; ring

end lipschitz_approximation

end spectral_character_approximation.main_structure_spectral_character_approximation

end
