module
public import Proofs.height_bounds_constructions
public import Proofs.distance_squared_lattice_bounds
public import Proofs.reduction_map_monotonicity
public import Proofs.reduction_map_commutes
public import Proofs.projection_norm_lipschitz

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.quadratic_form_distance

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {C : Type} [Fintype C] [DecidableEq C] {p : transcendental_witness L}
  (D : field_construction_data_main_existence_theorem_3 w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p)

theorem quadratic_form_scalar_invariance {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (h : step_function_structure_matrix_step_filtration_foundations M) (q : K × K) {a : K} (ha : a ≠ 0) :
    h.box_sum_over_finite_set (a • q) = h.box_sum_over_finite_set q := by
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext b
  simp only [matrix_step_filtration_foundations.step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set, step_function_props.step_eval_eq]
  exact matrix_step_filtration_foundations.integral_element_structure.smul_eq_filtration_winding_number_lattice _ q ha

theorem algebraic_identity_inv_sq (a k n Or X : ℝ) (ha : a ≠ 0) (hk : k ≠ 0) :
    (a⁻¹ * (k⁻¹ * n)) ^ 2 + (n / (k * a)) ^ 2 - 2 * ((n ^ 2 / k - Or - 0 * X) / (k * a ^ 2)) =
      (2 * Or / k) / a ^ 2 := by
  field_simp
  ring

theorem distance_bound_at_infinity_quadratic_form_scalar_identities {Or : ℝ}
    (hOr : ∀ q, 2 * field_degree_bound_field_galois_approximation sc g ≤ q → (w.res p).integrated D.cur.D.prime_power_vanishing OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.good_reduction_element sc (D.signed_divisors.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.signed_divisors.τ) (some (.inr ()), D.signed_divisors.τ))
      D.signed_divisors.V x) :
    dist (D.def_height_bounds_and_constructions_2.box_sum_over_finite_set OnePoint.infty) (w.field_map p x) ≤ D.tolerance_epsilon + √(2 * Or / D.cur.k) / D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := by
  set Z := w.res p with one_point_weighted_sum_probabilistic_independence_bounds
  set h := D.cur.D.prime_power_vanishing with hh
  set k := D.cur.k with k_def
  set a : ℝ≥0 := D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal with ha_def
  have hβ := g.beta_pos_x
  have h_key_result_3 : g.β ≤ D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := D.signed_divisors.beta_le_complexity
  have h_sup_nonneg : 0 < D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := lt_of_lt_of_le hβ h_key_result_3
  have h_ceil_bound_3 : (a : ℝ) = D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := Real.coe_toNNReal _ h_sup_nonneg.le
  have ha : 0 < a := by rw [← NNReal.coe_pos, h_ceil_bound_3]; exact h_sup_nonneg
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
  set ceil_ratio_k : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0] with h_vec_mul_zero_2
  have h_det_pos_2 : ceil_ratio_k.det = 1 := by simp [h_vec_mul_zero_2, Matrix.det_fin_two]
  have hgx : ceil_ratio_k.map p.1.ι = one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint (algebraic_closure_zmod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h_vec_mul_zero_2, one_point_matrix_matrix_step_filtration_foundations]
  have house_zero_eq_zero_house_function_and_theta_polynomials : matrix_to_pair (toF ceil_ratio_k : Matrix (Fin 2) (Fin 2) L) = (-1 : L) • ((1, 0) : L × L) := by
    simp [h_vec_mul_zero_2, matrix_to_pair, toF]
  have hoff : D.cur.D.bounded_prime_predicate (matrix_to_pair (toF ceil_ratio_k : Matrix (Fin 2) (Fin 2) L)) := by
    rw [house_zero_eq_zero_house_function_and_theta_polynomials]
    refine ⟨by simp, fun v => ?_⟩
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, D.cur.hg v, modified_weights, toF]
  have last_component_5 : h.box_sum_over_finite_set (matrix_to_pair (toF ceil_ratio_k : Matrix (Fin 2) (Fin 2) L)) = h.box_sum_over_finite_set (1, 0) := by
    rw [house_zero_eq_zero_house_function_and_theta_polynomials]; exact quadratic_form_scalar_invariance h _ (by norm_num)
  have hR : ∀ v, D.cur.D.R v ≤ D.signed_divisors.R₀ := fun v => (D.cur.hR v).le
  have h_homomorphism_bound : Z.integrated h OnePoint.infty (max (2 * (D.signed_divisors.R₀ + 3)) (2 * field_degree_bound_field_galois_approximation sc g)) ≤ Or :=
    hOr _ (le_max_right _ _)
  set u : w.W.M.F := (k : ℝ≥0)⁻¹ • h.box_sum_over_finite_set (1, 0) with hu
  set Φ := a⁻¹ • Z.field_map u with hΦ
  have component_weight : a • Φ = Z.field_map u := by rw [hΦ, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have he : dist (Z.field_map ((k : ℝ≥0)⁻¹ • h.box_sum_over_finite_set (matrix_to_pair (toF ceil_ratio_k : Matrix (Fin 2) (Fin 2) L)))) (a • Φ) ≤ 0 := by
    rw [last_component_5, component_weight, dist_self]
  have key := reduction_data_field_valuation_galois.distance_squared_upper_bound_refined Z D.cur.D transfer_prop_a hR ha h_det_pos_2 hgx hoff (le_max_left _ _) h_homomorphism_bound he
  rw [last_component_5] at key
  have h_top_factor : p_adic_norm_formula Φ = (a : ℝ)⁻¹ * ((k : ℝ)⁻¹ * p_adic_norm_formula (h.box_sum_over_finite_set (1, 0))) := by
    rw [hΦ, normed_smul_metric_space.norm_smul_nnreal, (reduction_data_field_valuation_galois.map_preserves_lattice_configuration_box_element_3 Z u).2, hu, normed_smul_metric_space.norm_smul_nnreal]
    simp only [NNReal.coe_inv, NNReal.coe_natCast]
  have squared_norm_bound : p_adic_norm_formula (Z.enumerate_inl_index h k a) = p_adic_norm_formula (h.box_sum_over_finite_set (1, 0)) / ((k : ℝ) * a) := by
    rw [reduction_data_field_valuation_galois.scaled_section_norm, reduction_data_field_valuation_galois.specialization_eq_scaled_section_coefficient_bounds_3 Z h (p := ((1, 0) : L × L)) (by simp)]
  rw [h_top_factor, squared_norm_bound] at key
  have strict_fderiv_matrix_exp : dist ((Z.enumerate_inl_index h k a).box_sum_over_finite_set OnePoint.infty) Φ ^ 2 ≤ (2 * Or / k) / (a : ℝ) ^ 2 := by
    exact key.trans (le_of_eq (algebraic_identity_inv_sq (a : ℝ) (k : ℝ) (p_adic_norm_formula (h.box_sum_over_finite_set (1, 0))) Or (p_adic_norm_formula (Z.field_specialization_construction h))
      (NNReal.coe_pos.2 ha).ne' h_k_pos.ne'))
  have moller_column_decomposition : dist ((Z.enumerate_inl_index h k a).box_sum_over_finite_set OnePoint.infty) Φ ≤ √(2 * Or / k) / a := by
    have hs : √((2 * Or / k) / (a : ℝ) ^ 2) = √(2 * Or / k) / a := by
      rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg a)]
    rw [← hs, ← abs_of_nonneg (dist_nonneg (x := (Z.enumerate_inl_index h k a).box_sum_over_finite_set OnePoint.infty) (y := Φ))]
    exact Real.abs_le_sqrt strict_fderiv_matrix_exp
  have hfi : dist ((k : ℝ≥0)⁻¹ • (h.box_sum_over_finite_set (1, 0)).is_rat_of) (a • x) ≤ g.β / sc.T ^ 9 := D.cur.galois_approx_bound_4 x hx
  have h_sieve_weight_2 : |(h.box_sum_over_finite_set (1, 0)).step_mean| ≤ k * g.β / sc.T ^ 100 := D.cur.mean (1, 0) (by simp)
  have h_val_ideal : dist u ((k : ℝ≥0)⁻¹ • (h.box_sum_over_finite_set (1, 0)).is_rat_of) = (k : ℝ)⁻¹ * |(h.box_sum_over_finite_set (1, 0)).step_mean| := by
    rw [hu, normed_smul_metric_space.dist_smul_nnreal, dist_comm, matrix_reduction_relation.dist_eq_abs_val]
    simp
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_t_sq_ge_9 : 0 < sc.T ^ 9 := pow_pos valuation_subring_integral 9
  have h_sc_lower_bound : sc.T ^ 9 ≤ sc.T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_tendsto_sum_2 : dist u (a • x) ≤ 2 * g.β / sc.T ^ 9 := by
    have h1 := dist_triangle u ((k : ℝ≥0)⁻¹ • (h.box_sum_over_finite_set (1, 0)).is_rat_of) (a • x)
    have h2 : (k : ℝ)⁻¹ * |(h.box_sum_over_finite_set (1, 0)).step_mean| ≤ g.β / sc.T ^ 9 := by
      calc (k : ℝ)⁻¹ * |(h.box_sum_over_finite_set (1, 0)).step_mean| ≤ (k : ℝ)⁻¹ * (k * g.β / sc.T ^ 100) :=
            mul_le_mul_of_nonneg_left h_sieve_weight_2 (inv_nonneg.2 h_k_pos.le)
        _ = g.β / sc.T ^ 100 := by field_simp
        _ ≤ g.β / sc.T ^ 9 := div_le_div_of_nonneg_left hβ.le h_t_sq_ge_9 h_sc_lower_bound
    rw [h_val_ideal] at h1
    have : 2 * g.β / sc.T ^ 9 = g.β / sc.T ^ 9 + g.β / sc.T ^ 9 := by ring
    linarith
  have modular_difference_expression_derivative : dist Φ (Z.field_map x) ≤ D.tolerance_epsilon := by
    have h1 : (a : ℝ) * dist Φ (Z.field_map x) ≤ 2 * g.β / sc.T ^ 9 := by
      rw [← normed_smul_metric_space.dist_smul_nnreal, component_weight, ← reduction_data_field_valuation_galois.proj_smul_x]
      exact (reduction_data_field_valuation_galois.dist_nonexpanding_under Z _ _).trans h_tendsto_sum_2
    have h2 : (a : ℝ) * dist Φ (Z.field_map x) ≤ (a : ℝ) * (2 / sc.T ^ 9) := by
      refine h1.trans ?_
      rw [mul_div_assoc', mul_comm (a : ℝ) 2]
      exact div_le_div_of_nonneg_right (by rw [h_ceil_bound_3]; linarith) h_t_sq_ge_9.le
    have h3 := le_of_mul_le_mul_left h2 (NNReal.coe_pos.2 ha)
    refine h3.trans (le_of_eq_of_le rfl ?_)
    unfold field_construction_data_main_existence_theorem_3.tolerance_epsilon
    have hz : sc.T ^ (-9 : ℤ) = (sc.T ^ 9)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [hz]
    have : 0 < (sc.T ^ 9)⁻¹ := inv_pos.2 h_t_sq_ge_9
    rw [div_eq_mul_inv]
    linarith
  have hξ : D.def_height_bounds_and_constructions_2 = Z.enumerate_inl_index h k a := rfl
  have h_main_bound_2 : w.field_map p x = Z.field_map x := rfl
  rw [hξ, h_main_bound_2, ← h_ceil_bound_3]
  calc dist ((Z.enumerate_inl_index h k a).box_sum_over_finite_set OnePoint.infty) (Z.field_map x)
      ≤ dist ((Z.enumerate_inl_index h k a).box_sum_over_finite_set OnePoint.infty) Φ + dist Φ (Z.field_map x) := dist_triangle _ _ _
    _ ≤ √(2 * Or / k) / a + D.tolerance_epsilon := add_le_add moller_column_decomposition modular_difference_expression_derivative
    _ = D.tolerance_epsilon + √(2 * Or / k) / a := add_comm _ _

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.quadratic_form_distance
