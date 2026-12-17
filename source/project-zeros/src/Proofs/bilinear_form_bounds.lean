module

public import Proofs.independent_galois_extension
public import Proofs.weighted_sum_distributivity
public import Proofs.restricted_function_eval
public import Proofs.weight_function_properties
public import Proofs.multilinear_form_sieve_bound
public import Proofs.diophantine_approximation_bound_2
public import Proofs.convex_combination_flow
public import Proofs.neg_relation_norm_vanishing
public import Proofs.bilinear_form_subadditivity_2
public import Proofs.bilinear_distance_bounds
public import Proofs.operator_norm_and_concentration
public import Proofs.map_distance_parallelogram
public import Proofs.galois_field_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem neg_relation_norm_vanishing.area_equals_beta_times_Z (E : main_structure_spectral_character_approximation L) : (E.A : ℝ) = E.g.β * E.Z := by
  unfold main_structure_spectral_character_approximation.A
  exact Real.coe_toNNReal _ (mul_nonneg E.g.beta_pos_x.le (le_trans (by norm_num) E.lower_bound_z))

theorem neg_relation_norm_vanishing.bound_N_times_T_inv (E : main_structure_spectral_character_approximation L) (k : ℕ) :
    (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.beta_pos_x
  have he : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos h_z_nonneg k)
  set gamma_in_level3_implies : ℝ := E.Z⁻¹ with hzi
  have h_bound_27 : 0 < gamma_in_level3_implies := inv_pos.mpr h_z_nonneg
  have level3_bound : gamma_in_level3_implies ≤ 1 / 100 := by
    rw [hzi]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have z_mul_gamma_eq_one : E.Z * gamma_in_level3_implies = 1 := mul_inv_cancel₀ h_z_nonneg.ne'
  have hw : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * gamma_in_level3_implies * gamma_in_level3_implies := by
    rw [hzi, pow_add, mul_inv, pow_two, mul_inv]; ring
  rw [neg_relation_norm_vanishing.area_equals_beta_times_Z, hw]
  have aeval_homogeneous_scaling_span_integrality_transcendence : gamma_in_level3_implies + 2 * (gamma_in_level3_implies * gamma_in_level3_implies) ≤ 1 := by nlinarith
  have hbe : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  have h1 : E.g.β * E.Z * ((E.Z ^ k)⁻¹ * gamma_in_level3_implies * gamma_in_level3_implies) = E.g.β * (E.Z ^ k)⁻¹ * gamma_in_level3_implies := by
    linear_combination (E.g.β * (E.Z ^ k)⁻¹ * gamma_in_level3_implies) * z_mul_gamma_eq_one
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left aeval_homogeneous_scaling_span_integrality_transcendence hbe]

theorem neg_relation_norm_vanishing.dist_bound_on_norm {K : Type} [Field K] {N : finite_strict_complete_distance.{0} K} {ξ α k ζ : N.F} {t : ℝ≥0} (ht : 1 ≤ t)
    {e R : ℝ} (he : 0 ≤ e) (hR : 0 ≤ R) (hd : dist ξ α ≤ norm_from_origin k) (hk : norm_from_origin k ^ 2 - e ≤ inner_product_form ξ k)
    (hα : inner_product_form α (ζ ⊞₂ t • k) ≤ (1 + t) * e + R * e) :
    inner_product_form ξ ζ ≤ inner_product_form k ζ + norm_from_origin ζ ^ 2 / (2 * t) + 2 * t * ((2 + R) * e) := by
  have height_of_finite_family_nonneg : (0 : ℝ≥0) < t := lt_of_lt_of_le one_pos ht
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ t := by exact_mod_cast ht
  refine spectral_character_approximation.dense_embedding_data.triangle_bound height_of_finite_family_nonneg hd ?_ ?_
  · nlinarith [mul_nonneg hR he]
  · have h := mul_nonneg (sub_nonneg.2 height_eq_one_when_in_ring) (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + R) he)
    nlinarith

theorem neg_relation_norm_vanishing.cubic_weighted_inequality {D W : ℝ} (hD : 1 ≤ D) (hW : 1 ≤ W) :
    (D ^ 3 * W ^ 2)⁻¹ + D ^ 2 / (2 * (D ^ 2 * W)) + 2 * (D ^ 2 * W) * ((2 + D) * (D ^ 3 * W ^ 2)⁻¹) ≤
      8 * W⁻¹ := by
  have hD0 : 0 < D := by linarith
  have h_w_nonneg_2 : 0 < W := by linarith
  have valuation_descend : (1 : ℝ) ≤ D ^ 3 := one_le_pow₀ hD
  have h1 : (D ^ 3 * W ^ 2)⁻¹ ≤ W⁻¹ := by
    apply inv_anti₀ h_w_nonneg_2
    nlinarith
  have h2 : D ^ 2 / (2 * (D ^ 2 * W)) = W⁻¹ / 2 := by
    field_simp
  have h3 : 2 * (D ^ 2 * W) * ((2 + D) * (D ^ 3 * W ^ 2)⁻¹) = (4 / D + 2) * W⁻¹ := by
    field_simp
    ring
  have h4 : 4 / D ≤ 4 := div_le_self (by norm_num) hD
  have h_surj_4 : 0 ≤ W⁻¹ := by positivity
  rw [h2, h3]
  nlinarith

theorem neg_relation_norm_vanishing.power_identities_for_large_base {Z : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (N k : ℕ) :
    Z ^ (2 * N + k + 6) = (Z ^ N) ^ 2 * Z ^ (k + 6) ∧ Z ^ (3 * N + 2 * k + 12) = (Z ^ N) ^ 3 * (Z ^ (k + 6)) ^ 2 ∧
      8 * (Z ^ (k + 6))⁻¹ ≤ (Z ^ (k + 2))⁻¹ ∧ Z * (Z ^ (k + 6))⁻¹ ≤ (Z ^ (k + 2))⁻¹ := by
  have h_z_nonneg : 0 < Z := by linarith
  have hW : Z ^ (k + 6) = Z ^ (k + 2) * Z ^ 4 := by rw [← pow_add]
  have hP : 0 < Z ^ (k + 2) := pow_pos h_z_nonneg _
  have iterate_height_growth : 8 ≤ Z ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) one_point_weighted_sum_probabilistic_independence_bounds 4]
  have h_cubic_bound_10 : Z ≤ Z ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) one_point_weighted_sum_probabilistic_independence_bounds 3]
  refine ⟨by rw [← pow_mul, ← pow_add]; congr 1; ring, by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring, ?_, ?_⟩
  · have hi : 0 < (Z ^ (k + 2))⁻¹ := inv_pos.mpr hP
    have z_sub_x_ne_zero : 8 * (Z ^ 4)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact iterate_height_growth
    rw [hW, mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left z_sub_x_ne_zero hi.le]
  · have hi : 0 < (Z ^ (k + 2))⁻¹ := inv_pos.mpr hP
    have h4 : Z * (Z ^ 4)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h_cubic_bound_10
    rw [hW, mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left h4 hi.le]

set_option maxHeartbeats 800000 in
theorem lower_bound_on_bilinear_form_diophantine_approximation_main_10 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, (E.A : ℝ) * F.count_ones_squared_times_one_minus_inverse_m - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (F.indexed_c j) (F.S_k j) - E.S.b F.C_normalized (F.S_k j) := by
  intro κ k
  obtain ⟨κ', cN, h_prop_image⟩ := neg_relation_norm_vanishing.vanishing_and_bound_for_small_elements (L := L) κ
  obtain ⟨weight_bound_witness, solution_bundle_eq⟩ := weight_bound_existence (L := L) κ
  obtain ⟨h_invariant_eq, h_cast_left⟩ := invariant_equality (L := L)
  obtain ⟨h_constants_exist, unit_factorization_2⟩ := existence_of_constants (L := L)
  obtain ⟨conditional_weight_function, hP⟩ := neg_relation_norm_vanishing.existence_of_lower_bound_constant hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨convex_approx, theta_in_nonunits⟩ := convex_combination_approximation hH (2 * (κ' + κ + 1) + k + 6) (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_approx_exists_2, local_hyp⟩ := approximation_main_diophantine_approximation_main_10 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_main_ineq_2, hSt⟩ := multilinear_form_bound_diophantine_approximation_main_10 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨param_bound, hU⟩ := b_function_upper_bound (L := L) (κ + 1) (k + 2)
  refine ⟨cN + weight_bound_witness + h_invariant_eq + h_constants_exist + conditional_weight_function + convex_approx + h_approx_exists_2 + h_main_ineq_2 + param_bound, fun E hE F hM j => ?_⟩
  have intro_hypothesis : ∀ c', c' ≤ cN + weight_bound_witness + h_invariant_eq + h_constants_exist + conditional_weight_function + convex_approx + h_approx_exists_2 + h_main_ineq_2 + param_bound → E.valid_encoding_structure_conditional_midpoint_protocol c' := fun _ h => hE.mono h
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  set N := κ' + κ + 1 with hN
  obtain ⟨one_le_dim_2, hpow2, h_ack_bound, sep_implies_finite⟩ := neg_relation_norm_vanishing.power_identities_for_large_base one_point_weighted_sum_probabilistic_independence_bounds N k
  set a := 2 * N + k + 6 with ha
  obtain ⟨hp0, -, hnp, -⟩ := h_prop_image E (intro_hypothesis cN (by omega)) F hM
  obtain ⟨h_param_bounds, -, -, -⟩ := unit_factorization_2 E (intro_hypothesis h_constants_exist (by omega)) F
  have param_size_bounds_3 : E.parameter_size_constraints_complexity_degree_bounds F.m F.sigma_r_V F.q := h_param_bounds F.sigma_r_V (by simp) F.q (by simp)
  have bilinear_form_action_on_f_i : E.parameter_size_constraints_complexity_degree_bounds F.m F.s F.q := h_param_bounds F.s (by simp) F.q (by simp)
  obtain ⟨-, -, -, h_destructured_component, -⟩ := param_size_bounds_3
  obtain ⟨-, -, -, h_form_action, -⟩ := bilinear_form_action_on_f_i
  have hC := solution_bundle_eq E (intro_hypothesis weight_bound_witness (by omega)) F hM 1 le_rfl
  rw [F.weighted_sum_of_ones] at hC
  obtain ⟨-, valuation_compat_3, cost_bound_scaled⟩ := hC
  have hs1 : (Pi.single j (1 : ℝ≥0) : Fin F.M → ℝ≥0) ≤ 1 := by
    intro i; simp only [Pi.one_apply, Pi.single_apply]; split_ifs <;> simp
  have h_pair_elim := solution_bundle_eq E (intro_hypothesis weight_bound_witness (by omega)) F hM (Pi.single j 1) hs1
  rw [F.weighted_sum_single_basis_construction_and_lipschitz_estimates j] at h_pair_elim
  obtain ⟨-, h_eliminate, -⟩ := h_pair_elim
  have h_main : norm_from_origin (F.indexed_c j) = F.count_ones := h_cast_left E (intro_hypothesis h_invariant_eq (by omega)) F j
  obtain ⟨h_countable_poly, -⟩ := hP E (intro_hypothesis conditional_weight_function (by omega)) F hM
  have h_applied_j := h_countable_poly j
  have hu0 : (F.p ⊞₂ F.indexed_c j).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hp0, h_eliminate, add_zero]
  have hpi := local_hyp E (intro_hypothesis h_approx_exists_2 (by omega)) F hM j
  obtain ⟨tt, h_norm_sq_nonneg⟩ : ∃ tt : ℝ≥0, (tt : ℝ) = E.Z ^ a := ⟨⟨E.Z ^ a, by positivity⟩, rfl⟩
  have one_le_tt : 1 ≤ tt := by rw [← NNReal.coe_le_coe, NNReal.coe_one, h_norm_sq_nonneg]; exact one_le_pow₀ jac_det_field
  have analytic_at_m : (F.M : ℝ) ≤ E.Z ^ a := hM.trans (pow_le_pow_right₀ jac_det_field (by omega))
  have hpb := theta_in_nonunits E (intro_hypothesis convex_approx (by omega)) F analytic_at_m j tt one_le_tt h_norm_sq_nonneg.le
  have hwt : (fun i : Fin F.M => if i = j then (1 : ℝ≥0) else (1 + tt)⁻¹) ≤ 1 := by
    intro i
    simp only [Pi.one_apply]
    split_ifs
    · exact le_rfl
    · exact inv_le_one_of_one_le₀ le_self_add
  have hst := hSt E (intro_hypothesis h_main_ineq_2 (by omega)) F hM F.sigma_r_V F.s _ h_destructured_component h_form_action (function_inequalities F).2.1 (fun _ _ _ => le_rfl) hwt
  have hst' : inner_product_form (E.S.residual_map F.p) (E.S.residual_map (F.idempotent_decomposition_properties fun i => if i = j then 1 else (1 + tt)⁻¹)) ≤
      (E.Z ^ (3 * N + 2 * k + 12))⁻¹ := hst
  have hx : F.S_k j = E.S.base_point (E.A • (F.p ⊞₂ F.indexed_c j)) := rfl
  have h2 := hU E (intro_hypothesis param_bound (by omega)) F.C (F.p ⊞₂ F.indexed_c j) valuation_compat_3 hu0 cost_bound_scaled
  rw [← hx] at h2
  have hb : inner_product_form (F.indexed_c j).is_rat_of (E.A • (F.p ⊞₂ F.indexed_c j)).is_rat_of ≤ E.S.b (F.indexed_c j) (F.S_k j) :=
    (E.S.pair_equiv_fin_mul.inner_product_and_distance_inequality _ _).1
  rw [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve h_eliminate, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve hu0, inner_smul_right_normed_cone_structure] at hb
  have height_product_bound_height_invariance_and_dependence := additive_pairing (F.indexed_c j) F.p (F.indexed_c j)
  rw [norm_sq_eq_sq_norm, h_main] at height_product_bound_height_invariance_and_dependence
  have h_b_eq_scaled : E.S.b F.C_normalized (F.S_k j) = (F.M : ℝ)⁻¹ * E.S.b F.C (F.S_k j) := by
    have h := E.S.pair_equiv_fin_mul.b_scales_linearly ((F.M : ℝ≥0)⁻¹) 0 F.C (F.S_k j)
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at h
    simpa [construction_parameters_structure.C_normalized] using h
  have hd : dist (E.S.residual_map (F.p ⊞₂ F.indexed_c j)) (E.S.residual_map F.p) ≤ norm_from_origin (E.S.residual_map (F.indexed_c j)) := by
    calc _ ≤ dist (F.p ⊞₂ F.indexed_c j) F.p := spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.operator_nonexpansive E.S _ _
      _ = norm_from_origin (F.indexed_c j) := by rw [dist_comm, dist_op_right]
      _ = _ := (spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S _).symm
  have degree_le_x := approximation_bounds_and_height_estimates.parallelogram_inequality_approximation_bounds_and_height_estimates E.S (F.indexed_c j) F.p
  rw [op_commutativity (F.indexed_c j) F.p] at degree_le_x
  have norm_c_le_z_pow_n : norm_from_origin F.C ≤ E.Z ^ N := cost_bound_scaled.trans (pow_le_pow_right₀ jac_det_field (by omega))
  have h_norm_bound_55 : norm_from_origin F.p ≤ E.Z ^ N := hnp.trans (pow_le_pow_right₀ jac_det_field (by omega))
  set e := (E.Z ^ (3 * N + 2 * k + 12))⁻¹ with he
  set D := E.Z ^ N with hD
  set W := E.Z ^ (k + 6) with hW
  have he0 : 0 ≤ e := by positivity
  have hD1 : (1 : ℝ) ≤ D := one_le_pow₀ jac_det_field
  have implies_sum_bounds : (1 : ℝ) ≤ W := one_le_pow₀ jac_det_field
  have valuation_descend : (1 : ℝ) ≤ D ^ 3 := one_le_pow₀ hD1
  have heq : e = (D ^ 3 * W ^ 2)⁻¹ := by rw [he, hpow2]
  have euler_eval_in_span : e ≤ W⁻¹ := by
    rw [heq]
    exact inv_anti₀ (by positivity)
      ((le_self_pow₀ implies_sum_bounds (by norm_num : (2 : ℕ) ≠ 0)).trans (le_mul_of_one_le_left (by positivity) valuation_descend))
  have ha0 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have beta_ne_zero : 0 ≤ E.g.β := E.g.beta_pos_x.le
  have hk : norm_from_origin (E.S.residual_map (F.indexed_c j)) ^ 2 - e ≤ inner_product_form (E.S.residual_map (F.p ⊞₂ F.indexed_c j)) (E.S.residual_map (F.indexed_c j)) := by
    rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S]
    linarith
  have hα : inner_product_form (E.S.residual_map F.p) (E.S.residual_map F.C ⊞₂ tt • E.S.residual_map (F.indexed_c j)) ≤ (1 + tt) * e + D * e := by
    have h1 := entropy_decomposition_determinant.normed_smul_metric_space.inner_lipschitz_in_second_arg (E.S.residual_map F.p) (E.S.residual_map F.C ⊞₂ tt • E.S.residual_map (F.indexed_c j))
      ((1 + tt) • E.S.residual_map (F.idempotent_decomposition_properties fun i => if i = j then 1 else (1 + tt)⁻¹))
    rw [inner_smul_right_normed_cone_structure] at h1
    have h_norm_bound_26 : norm_from_origin (E.S.residual_map F.p) ≤ D := by rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S]; exact h_norm_bound_55
    have h3 := mul_le_mul h_norm_bound_26 hpb dist_nonneg (by positivity)
    have h4 := mul_le_mul_of_nonneg_left hst' (show (0 : ℝ) ≤ ((1 + tt : ℝ≥0) : ℝ) by positivity)
    push_cast at h1 h4 ⊢
    linarith
  have hcone := neg_relation_norm_vanishing.dist_bound_on_norm (ξ := E.S.residual_map (F.p ⊞₂ F.indexed_c j)) (α := E.S.residual_map F.p)
    (k := E.S.residual_map (F.indexed_c j)) (ζ := E.S.residual_map F.C) one_le_tt he0 (by positivity : (0 : ℝ) ≤ D) hd hk hα
  rw [h_norm_sq_nonneg, one_le_dim_2] at hcone
  have h_norm_bound_47 : norm_from_origin (E.S.residual_map F.C) ^ 2 ≤ D ^ 2 := by
    rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S]
    exact pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) norm_c_le_z_pow_n 2
  have hq : norm_from_origin (E.S.residual_map F.C) ^ 2 / (2 * (D ^ 2 * W)) ≤ D ^ 2 / (2 * (D ^ 2 * W)) :=
    div_le_div_of_nonneg_right h_norm_bound_47 (by positivity)
  have cubic_weighted_ineq := neg_relation_norm_vanishing.cubic_weighted_inequality hD1 implies_sum_bounds
  rw [← heq] at cubic_weighted_ineq
  have h_dist_bound_27 : inner_product_form (E.S.residual_map (F.indexed_c j)) (E.S.residual_map F.C) ≤ F.count_ones ^ 2 + e := by rw [inner_symm_normed_cone_structure]; exact hpi
  have hI : inner_product_form (E.S.residual_map F.C) (E.S.residual_map (F.p ⊞₂ F.indexed_c j)) ≤ F.count_ones ^ 2 + (E.Z ^ (k + 2))⁻¹ := by
    rw [inner_symm_normed_cone_structure]
    linarith
  have submatrix_from_rows : (E.A : ℝ) * e ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    rw [neg_relation_norm_vanishing.area_equals_beta_times_Z]
    have h1 : E.Z * e ≤ E.Z * W⁻¹ := mul_le_mul_of_nonneg_left euler_eval_in_span h_z_nonneg.le
    have := mul_le_mul_of_nonneg_left (h1.trans sep_implies_finite) beta_ne_zero
    linarith
  have ideal_restriction_norm_bound : (E.A : ℝ) * F.count_ones ^ 2 - E.g.β * (E.Z ^ (k + 2))⁻¹ ≤ E.S.b (F.indexed_c j) (F.S_k j) := by
    have := mul_le_mul_of_nonneg_left (show F.count_ones ^ 2 - e ≤ inner_product_form (F.indexed_c j) (F.p ⊞₂ F.indexed_c j) by linarith) ha0
    linarith
  have h_sum_bound_3 := neg_relation_norm_vanishing.bound_N_times_T_inv E k
  rw [h_b_eq_scaled]
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.one_le_m_plus_one
  have h_inv_pos_4 : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
  have h_inv_le_one : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
  have hw0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have hs_proj : E.S.b F.C (F.S_k j) ≤ (E.A : ℝ) * F.count_ones ^ 2 + ((E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + E.g.β * (E.Z ^ (k + 2))⁻¹) := by
    have := mul_le_mul_of_nonneg_left hI ha0
    linarith
  have hMb := mul_le_mul_of_nonneg_left hs_proj h_inv_pos_4
  have hM2 := mul_le_mul_of_nonneg_right h_inv_le_one
    (show 0 ≤ (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + E.g.β * (E.Z ^ (k + 2))⁻¹ by positivity)
  have hρ : (E.A : ℝ) * F.count_ones_squared_times_one_minus_inverse_m = (E.A : ℝ) * F.count_ones ^ 2 - (F.M : ℝ)⁻¹ * ((E.A : ℝ) * F.count_ones ^ 2) := by
    simp only [construction_parameters_structure.count_ones_squared_times_one_minus_inverse_m]; ring
  rw [hρ]
  linarith

set_option maxHeartbeats 800000 in
theorem upper_bound_on_bilinear_form (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.Y_sum_component F.x' ≤ (E.A : ℝ) * norm_from_origin F.Y_sum_component ^ 2 + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨κ', cN, h_prop_image⟩ := neg_relation_norm_vanishing.vanishing_and_bound_for_small_elements (L := L) κ
  obtain ⟨weight_bound_witness, solution_bundle_eq⟩ := weight_bound_existence (L := L) κ
  obtain ⟨h_constants_exist, unit_factorization_2⟩ := existence_of_constants (L := L)
  obtain ⟨conditional_weight_function, hP⟩ := neg_relation_norm_vanishing.existence_of_lower_bound_constant hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_approx_dist, h_eval_eq_zero⟩ := approximation_distance_bound_diophantine_approximation_main_10 hH (2 * (κ' + κ + 1) + k + 6) (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨h_main_ineq_2, hSt⟩ := multilinear_form_bound_diophantine_approximation_main_10 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨approx_bound_exists, h_diag⟩ := main_approximation_bound_diophantine_approximation_main_10_2 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨param_bound, hU⟩ := b_function_upper_bound (L := L) κ' (k + 2)
  refine ⟨cN + weight_bound_witness + h_constants_exist + conditional_weight_function + h_approx_dist + h_main_ineq_2 + approx_bound_exists + param_bound, fun E hE F hM => ?_⟩
  have intro_hypothesis : ∀ c', c' ≤ cN + weight_bound_witness + h_constants_exist + conditional_weight_function + h_approx_dist + h_main_ineq_2 + approx_bound_exists + param_bound → E.valid_encoding_structure_conditional_midpoint_protocol c' := fun _ h => hE.mono h
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  set N := κ' + κ + 1 with hN
  obtain ⟨one_le_dim_2, hpow2, h_ack_bound, sep_implies_finite⟩ := neg_relation_norm_vanishing.power_identities_for_large_base one_point_weighted_sum_probabilistic_independence_bounds N k
  set a := 2 * N + k + 6 with ha
  obtain ⟨hp0, h_nonzero_denominator, hnp, h_norm_sq_eq_2⟩ := h_prop_image E (intro_hypothesis cN (by omega)) F hM
  obtain ⟨h_param_bounds, -, -, -⟩ := unit_factorization_2 E (intro_hypothesis h_constants_exist (by omega)) F
  have param_size_bounds_3 : E.parameter_size_constraints_complexity_degree_bounds F.m F.sigma_r_V F.q := h_param_bounds F.sigma_r_V (by simp) F.q (by simp)
  obtain ⟨-, -, -, h_destructured_component, -⟩ := param_size_bounds_3
  have h_wm_formula : (fun _ : Fin F.M => (F.M : ℝ≥0)⁻¹) ≤ 1 := fun _ =>
    inv_le_one_of_one_le₀ (by exact_mod_cast F.one_le_m_plus_one)
  have index_membership := solution_bundle_eq E (intro_hypothesis weight_bound_witness (by omega)) F hM _ h_wm_formula
  rw [F.weighted_sum_of_inverse_card] at index_membership
  obtain ⟨-, h_c_nonneg, h_third_component_6⟩ := index_membership
  obtain ⟨-, h_p_exists⟩ := hP E (intro_hypothesis conditional_weight_function (by omega)) F hM
  have hu0 : (F.p ⊞₂ F.C_normalized).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hp0, h_c_nonneg, add_zero]
  have hpy := (h_diag E (intro_hypothesis approx_bound_exists (by omega)) F hM).1
  obtain ⟨tt, h_norm_sq_nonneg⟩ : ∃ tt : ℝ≥0, (tt : ℝ) = E.Z ^ a := ⟨⟨E.Z ^ a, by positivity⟩, rfl⟩
  have one_le_tt : 1 ≤ tt := by rw [← NNReal.coe_le_coe, NNReal.coe_one, h_norm_sq_nonneg]; exact one_le_pow₀ jac_det_field
  have analytic_at_m : (F.M : ℝ) ≤ E.Z ^ a := hM.trans (pow_le_pow_right₀ jac_det_field (by omega))
  obtain ⟨h_deriv_on_ratfunc, h_witness_4, h_result_9⟩ := h_eval_eq_zero E (intro_hypothesis h_approx_dist (by omega)) F analytic_at_m tt one_le_tt h_norm_sq_nonneg.le
  have hu1 : tt / (1 + tt) ≤ 1 := by rw [div_le_one (by positivity)]; exact le_add_self
  have h_is_pull_family_3 : bounded_measurable_function.is_pull_family E.g F.m ((tt / (1 + tt)) • F.sigma_r_V) := scaling_preservation_diophantine_approximation_main_10 h_destructured_component hu1
  have hUS : ∀ τ j μ, ((tt / (1 + tt)) • F.sigma_r_V) τ j μ ≤ F.s τ j μ := by
    intro τ j μ
    have h1 := (function_inequalities F).2.1 τ j μ
    calc ((tt / (1 + tt)) • F.sigma_r_V) τ j μ = (tt / (1 + tt)) * F.sigma_r_V τ j μ := rfl
      _ ≤ 1 * F.sigma_r_V τ j μ := mul_le_mul_of_nonneg_right hu1 zero_le
      _ = F.sigma_r_V τ j μ := one_mul _
      _ ≤ F.s τ j μ := h1
  have hst := hSt E (intro_hypothesis h_main_ineq_2 (by omega)) F hM _ _ _ h_is_pull_family_3 h_witness_4 hUS h_result_9 h_wm_formula
  rw [F.weighted_sum_of_inverse_card] at hst
  have hx : F.x' = E.S.base_point (E.A • (F.p ⊞₂ F.C_normalized)) := rfl
  have h2 := hU E (intro_hypothesis param_bound (by omega)) F.Y_sum_component (F.p ⊞₂ F.C_normalized) h_nonzero_denominator hu0 h_norm_sq_eq_2
  rw [← hx] at h2
  have hd : dist (E.S.residual_map (F.p ⊞₂ F.C_normalized)) (E.S.residual_map F.C_normalized) ≤ norm_from_origin (E.S.residual_map F.p) := by
    calc _ ≤ dist (F.p ⊞₂ F.C_normalized) F.C_normalized := spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.operator_nonexpansive E.S _ _
      _ = norm_from_origin F.p := by rw [op_commutativity, dist_comm, dist_op_right]
      _ = _ := (spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S _).symm
  have degree_le_x := approximation_bounds_and_height_estimates.parallelogram_inequality_approximation_bounds_and_height_estimates E.S F.p F.C_normalized
  have norm_bound_11 : norm_from_origin F.C_normalized ≤ E.Z ^ N := h_third_component_6.trans (pow_le_pow_right₀ jac_det_field (by omega))
  have h_norm_bound_50 : norm_from_origin F.Y_sum_component ≤ E.Z ^ N := h_norm_sq_eq_2.trans (pow_le_pow_right₀ jac_det_field (by omega))
  set MX := E.ℛ.sieve_map_definition ((tt / (1 + tt)) • F.sigma_r_V) F.q F.X ⊞₂
    span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition (F.matrix_patch (tt / (1 + tt))) F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k) with subalgebra_from_hypotheses
  set e := (E.Z ^ (3 * N + 2 * k + 12))⁻¹ with he
  set D := E.Z ^ N with hD
  set W := E.Z ^ (k + 6) with hW
  have he0 : 0 ≤ e := by positivity
  have hD1 : (1 : ℝ) ≤ D := one_le_pow₀ jac_det_field
  have implies_sum_bounds : (1 : ℝ) ≤ W := one_le_pow₀ jac_det_field
  have heq : e = (D ^ 3 * W ^ 2)⁻¹ := by rw [he, hpow2]
  have ha0 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have beta_ne_zero : 0 ≤ E.g.β := E.g.beta_pos_x.le
  have hk : norm_from_origin (E.S.residual_map F.p) ^ 2 - e ≤ inner_product_form (E.S.residual_map (F.p ⊞₂ F.C_normalized)) (E.S.residual_map F.p) := by
    rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S]
    linarith
  have hα : inner_product_form (E.S.residual_map F.C_normalized) (E.S.residual_map F.Y_sum_component ⊞₂ tt • E.S.residual_map F.p) ≤ (1 + tt) * e + D * e := by
    have h1 := entropy_decomposition_determinant.normed_smul_metric_space.inner_lipschitz_in_second_arg (E.S.residual_map F.C_normalized) (E.S.residual_map F.Y_sum_component ⊞₂ tt • E.S.residual_map F.p) ((1 + tt) • E.S.residual_map MX)
    rw [inner_smul_right_normed_cone_structure] at h1
    have nonunit_shift_result : norm_from_origin (E.S.residual_map F.C_normalized) ≤ D := by rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S]; exact norm_bound_11
    have h3 := mul_le_mul nonunit_shift_result h_deriv_on_ratfunc dist_nonneg (by positivity)
    have hst' : inner_product_form (E.S.residual_map F.C_normalized) (E.S.residual_map MX) ≤ e := by rw [inner_symm_normed_cone_structure]; exact hst
    have h4 := mul_le_mul_of_nonneg_left hst' (show (0 : ℝ) ≤ ((1 + tt : ℝ≥0) : ℝ) by positivity)
    push_cast at h1 h4 ⊢
    linarith
  have hcone := neg_relation_norm_vanishing.dist_bound_on_norm (ξ := E.S.residual_map (F.p ⊞₂ F.C_normalized)) (α := E.S.residual_map F.C_normalized)
    (k := E.S.residual_map F.p) (ζ := E.S.residual_map F.Y_sum_component) one_le_tt he0 (by positivity : (0 : ℝ) ≤ D) hd hk hα
  rw [h_norm_sq_nonneg, one_le_dim_2] at hcone
  have norm_sq_bound_8 : norm_from_origin (E.S.residual_map F.Y_sum_component) ^ 2 ≤ D ^ 2 := by
    rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S]
    exact pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) h_norm_bound_50 2
  have hq : norm_from_origin (E.S.residual_map F.Y_sum_component) ^ 2 / (2 * (D ^ 2 * W)) ≤ D ^ 2 / (2 * (D ^ 2 * W)) :=
    div_le_div_of_nonneg_right norm_sq_bound_8 (by positivity)
  have cubic_weighted_ineq := neg_relation_norm_vanishing.cubic_weighted_inequality hD1 implies_sum_bounds
  rw [← heq] at cubic_weighted_ineq
  have hI : inner_product_form (E.S.residual_map F.Y_sum_component) (E.S.residual_map (F.p ⊞₂ F.C_normalized)) ≤ norm_from_origin F.Y_sum_component ^ 2 + (E.Z ^ (k + 2))⁻¹ := by
    rw [inner_symm_normed_cone_structure]
    linarith
  have h_sum_bound_3 := neg_relation_norm_vanishing.bound_N_times_T_inv E k
  have hw0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have hAI := mul_le_mul_of_nonneg_left hI ha0
  have h_submodule_le : 0 ≤ (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ := by positivity
  have h_beta_w_in_lattice : 0 ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by positivity
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation

end
