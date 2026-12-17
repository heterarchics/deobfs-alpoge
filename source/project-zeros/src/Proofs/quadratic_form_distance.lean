module
public import Proofs.lattice_search_constructions
public import Proofs.lattice_pairing_reduction
public import Proofs.distance_squared_lattice_bounds
public import Proofs.reduction_map_monotonicity
public import Proofs.reduction_map_commutes
public import Proofs.projection_norm_lipschitz

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.lattice_approximation_and_height_bounds.quadratic_form_distance

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.lattice_approximation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L}
  {S : dense_embedding_data w.tomasking_structure cp p} (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S)

theorem quadratic_form_scalar_invariance {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (h : step_function_structure_matrix_step_filtration_foundations M) (q : K × K) {a : K} (ha : a ≠ 0) :
    h.support_pair (a • q) = h.support_pair q := by
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext b
  simp only [matrix_step_filtration_foundations.step_function_structure_matrix_step_filtration_foundations.support_pair, step_function_props.step_eval_eq]
  exact matrix_step_filtration_foundations.integral_element_structure.smul_eq_filtration_winding_number_lattice _ q ha

theorem algebraic_identity_inv_sq (a k n Or X : ℝ) (ha : a ≠ 0) (hk : k ≠ 0) :
    (a⁻¹ * (k⁻¹ * n)) ^ 2 + (n / (k * a)) ^ 2 - 2 * ((n ^ 2 / k - Or - 0 * X) / (k * a ^ 2)) =
      (2 * Or / k) / a ^ 2 := by
  field_simp
  ring

theorem distance_bound_at_infinity_quadratic_form_distance {Or : ℝ}
    (hOr : ∀ q, 2 * field_degree_bound_field_galois_approximation sc g ≤ q → S.res.integrated D.cur.D.mk_step_function_data OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.good_reduction_element sc (D.theta_automorphic_forms.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.theta_automorphic_forms.τ) (some (.inr ()), D.theta_automorphic_forms.τ))
      D.theta_automorphic_forms.V x) :
    dist (D.def_height_bounds_and_constructions_2.support_pair OnePoint.infty) (S.residual_map x) ≤ D.tolerance_epsilon + √(2 * Or / D.cur.k) / D.theta_automorphic_forms.scaled_power_matrix := by
  set Z := S.res with one_point_weighted_sum_probabilistic_independence_bounds
  set h := D.cur.D.mk_step_function_data with hh
  set k := D.cur.k with k_def
  set a : ℝ≥0 := D.theta_automorphic_forms.scaled_power_matrix.toNNReal with ha_def
  have hβ := g.beta_pos_x
  have h_key_result_3 : g.β ≤ D.theta_automorphic_forms.scaled_power_matrix := D.theta_automorphic_forms.beta_le_complexity
  have h_sup_nonneg : 0 < D.theta_automorphic_forms.scaled_power_matrix := lt_of_lt_of_le hβ h_key_result_3
  have h_ceil_bound_11 : (a : ℝ) = D.theta_automorphic_forms.scaled_power_matrix := Real.coe_toNNReal _ h_sup_nonneg.le
  have ha : 0 < a := by rw [← NNReal.coe_pos, h_ceil_bound_11]; exact h_sup_nonneg
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have transfer_prop_a : 2 ≤ k := by
    have h1 : (2 : ℝ) ≤ sc.T ^ 60 := by
      calc (2 : ℝ) ≤ 100 := by norm_num
        _ ≤ sc.T := hT
        _ = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : (2 : ℝ) ≤ (⌈sc.T ^ 60⌉₊ : ℝ) := h1.trans (Nat.le_ceil _)
    rw [k_def, D.cur.hk]
    exact_mod_cast h2
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set ceil_ratio_k : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0] with h_vec_mul_zero
  have h_det_pos_3 : ceil_ratio_k.det = 1 := by simp [h_vec_mul_zero, Matrix.det_fin_two]
  have hgx : ceil_ratio_k.map p.1.ι = matrix_from_fin3 (OnePoint.infty : OnePoint (algebraic_closure_zmod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h_vec_mul_zero, matrix_from_fin3]
  have house_zero_eq_zero_house_function_and_theta_polynomials : matrix_to_pair (toF ceil_ratio_k : Matrix (Fin 2) (Fin 2) L) = (-1 : L) • ((1, 0) : L × L) := by
    simp [h_vec_mul_zero, matrix_to_pair, toF]
  have hoff : D.cur.D.twisted_all_steps_in_complement (matrix_to_pair (toF ceil_ratio_k : Matrix (Fin 2) (Fin 2) L)) := by
    rw [house_zero_eq_zero_house_function_and_theta_polynomials]
    refine ⟨by simp, fun v => ?_⟩
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, D.cur.hg v, upper_unipotent_matrix_field_valuation_galois, toF]
  have last_component_7 : h.support_pair (matrix_to_pair (toF ceil_ratio_k : Matrix (Fin 2) (Fin 2) L)) = h.support_pair (1, 0) := by
    rw [house_zero_eq_zero_house_function_and_theta_polynomials]; exact quadratic_form_scalar_invariance h _ (by norm_num)
  have hR : ∀ v, D.cur.D.R v ≤ D.theta_automorphic_forms.R₀ := fun v => (D.cur.hR v).le
  have h_homomorphism_bound : Z.integrated h OnePoint.infty (max (2 * (D.theta_automorphic_forms.R₀ + 3)) (2 * field_degree_bound_field_galois_approximation sc g)) ≤ Or :=
    hOr _ (le_max_right _ _)
  set u : w.W.M.F := (k : ℝ≥0)⁻¹ • h.support_pair (1, 0) with hu
  set Φ := a⁻¹ • Z.field_map u with hΦ
  have component_weight : a • Φ = Z.field_map u := by rw [hΦ, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have he : dist (Z.field_map ((k : ℝ≥0)⁻¹ • h.support_pair (matrix_to_pair (toF ceil_ratio_k : Matrix (Fin 2) (Fin 2) L)))) (a • Φ) ≤ 0 := by
    rw [last_component_7, component_weight, dist_self]
  have key := reduction_data_field_valuation_galois.distance_squared_upper_bound_refined Z D.cur.D transfer_prop_a hR ha h_det_pos_3 hgx hoff (le_max_left _ _) h_homomorphism_bound he
  rw [last_component_7] at key
  have h_top_factor : norm_from_origin Φ = (a : ℝ)⁻¹ * ((k : ℝ)⁻¹ * norm_from_origin (h.support_pair (1, 0))) := by
    rw [hΦ, normed_smul_metric_space.norm_smul_nnreal, (reduction_data_field_valuation_galois.restriction_preserves_invariants Z u).2, hu, normed_smul_metric_space.norm_smul_nnreal]
    simp only [NNReal.coe_inv, NNReal.coe_natCast]
  have squared_norm_bound_2 : norm_from_origin (Z.scaled_section_scaled_section_coefficient_bounds h k a) = norm_from_origin (h.support_pair (1, 0)) / ((k : ℝ) * a) := by
    rw [reduction_data_field_valuation_galois.scaled_section_norm, reduction_data_field_valuation_galois.specialization_eq_scaled_section_coefficient_bounds_3 Z h (p := ((1, 0) : L × L)) (by simp)]
  rw [h_top_factor, squared_norm_bound_2] at key
  have F_a_relation : dist ((Z.scaled_section_scaled_section_coefficient_bounds h k a).support_pair OnePoint.infty) Φ ^ 2 ≤ (2 * Or / k) / (a : ℝ) ^ 2 := by
    exact key.trans (le_of_eq (algebraic_identity_inv_sq (a : ℝ) (k : ℝ) (norm_from_origin (h.support_pair (1, 0))) Or (norm_from_origin (Z.field_specialization_construction h))
      (NNReal.coe_pos.2 ha).ne' h_k_pos.ne'))
  have moller_column_decomposition : dist ((Z.scaled_section_scaled_section_coefficient_bounds h k a).support_pair OnePoint.infty) Φ ≤ √(2 * Or / k) / a := by
    have hs : √((2 * Or / k) / (a : ℝ) ^ 2) = √(2 * Or / k) / a := by
      rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg a)]
    rw [← hs, ← abs_of_nonneg (dist_nonneg (x := (Z.scaled_section_scaled_section_coefficient_bounds h k a).support_pair OnePoint.infty) (y := Φ))]
    exact Real.abs_le_sqrt F_a_relation
  have hfi : dist ((k : ℝ≥0)⁻¹ • (h.support_pair (1, 0)).is_rat_of) (a • x) ≤ g.β / sc.T ^ 9 := D.cur.galois_approx_bound_4 x hx
  have h_sieve_weight_2 : |(h.support_pair (1, 0)).step_mean| ≤ k * g.β / sc.T ^ 100 := D.cur.mean (1, 0) (by simp)
  have h_val_ideal : dist u ((k : ℝ≥0)⁻¹ • (h.support_pair (1, 0)).is_rat_of) = (k : ℝ)⁻¹ * |(h.support_pair (1, 0)).step_mean| := by
    rw [hu, normed_smul_metric_space.dist_smul_nnreal, dist_comm, field_lifting_and_implicit_function.dist_eq_abs_val]
    simp
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_t_sq_ge_9 : 0 < sc.T ^ 9 := pow_pos valuation_subring_integral 9
  have h_sc_lower_bound : sc.T ^ 9 ≤ sc.T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_tendsto_sum : dist u (a • x) ≤ 2 * g.β / sc.T ^ 9 := by
    have h1 := dist_triangle u ((k : ℝ≥0)⁻¹ • (h.support_pair (1, 0)).is_rat_of) (a • x)
    have h2 : (k : ℝ)⁻¹ * |(h.support_pair (1, 0)).step_mean| ≤ g.β / sc.T ^ 9 := by
      calc (k : ℝ)⁻¹ * |(h.support_pair (1, 0)).step_mean| ≤ (k : ℝ)⁻¹ * (k * g.β / sc.T ^ 100) :=
            mul_le_mul_of_nonneg_left h_sieve_weight_2 (inv_nonneg.2 h_k_pos.le)
        _ = g.β / sc.T ^ 100 := by field_simp
        _ ≤ g.β / sc.T ^ 9 := div_le_div_of_nonneg_left hβ.le h_t_sq_ge_9 h_sc_lower_bound
    rw [h_val_ideal] at h1
    have : 2 * g.β / sc.T ^ 9 = g.β / sc.T ^ 9 + g.β / sc.T ^ 9 := by ring
    linarith
  have modular_difference_expression_derivative : dist Φ (Z.field_map x) ≤ D.tolerance_epsilon := by
    have h1 : (a : ℝ) * dist Φ (Z.field_map x) ≤ 2 * g.β / sc.T ^ 9 := by
      rw [← normed_smul_metric_space.dist_smul_nnreal, component_weight, ← reduction_data_field_valuation_galois.commutes_with_smul]
      exact (reduction_data_field_valuation_galois.dist_nonexpanding_under Z _ _).trans h_tendsto_sum
    have h2 : (a : ℝ) * dist Φ (Z.field_map x) ≤ (a : ℝ) * (2 / sc.T ^ 9) := by
      refine h1.trans ?_
      rw [mul_div_assoc', mul_comm (a : ℝ) 2]
      exact div_le_div_of_nonneg_right (by rw [h_ceil_bound_11]; linarith) h_t_sq_ge_9.le
    have h3 := le_of_mul_le_mul_left h2 (NNReal.coe_pos.2 ha)
    refine h3.trans (le_of_eq_of_le rfl ?_)
    unfold lattice_search_data.tolerance_epsilon
    have hz : sc.T ^ (-9 : ℤ) = (sc.T ^ 9)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [hz]
    have : 0 < (sc.T ^ 9)⁻¹ := inv_pos.2 h_t_sq_ge_9
    rw [div_eq_mul_inv]
    linarith
  have hξ : D.def_height_bounds_and_constructions_2 = Z.scaled_section_scaled_section_coefficient_bounds h k a := rfl
  have h_main_bound_3 : S.residual_map x = Z.field_map x := rfl
  rw [hξ, h_main_bound_3, ← h_ceil_bound_11]
  calc dist ((Z.scaled_section_scaled_section_coefficient_bounds h k a).support_pair OnePoint.infty) (Z.field_map x)
      ≤ dist ((Z.scaled_section_scaled_section_coefficient_bounds h k a).support_pair OnePoint.infty) Φ + dist Φ (Z.field_map x) := dist_triangle _ _ _
    _ ≤ √(2 * Or / k) / a + D.tolerance_epsilon := add_le_add moller_column_decomposition modular_difference_expression_derivative
    _ = D.tolerance_epsilon + √(2 * Or / k) / a := add_comm _ _

end spectral_character_approximation.lattice_approximation_and_height_bounds.quadratic_form_distance
