module
public import Proofs.field_sieve_height_constructions
public import Proofs.projection_norm_lipschitz

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace matrix_step_function_data_structure

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {C : Type} [Fintype C] [DecidableEq C] {p : transcendental_witness L}
  (D : matrix_step_function_data_structure w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p)

theorem height_sq_bound_from_distance (q : L × L) (hq : q ≠ 0) (x : w.W.M.F)
    (hd : dist (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.prime_power_vanishing.box_sum_over_finite_set q).is_rat_of) (D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x) ≤ g.β / sc.T ^ 9) :
    p_adic_norm_formula D.def_height_bounds_and_constructions_2 ^ 2 ≤ p_adic_norm_formula (w.field_map p x) ^ 2 + (p_adic_norm_formula (w.field_map p x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hξ : p_adic_norm_formula D.def_height_bounds_and_constructions_2 = p_adic_norm_formula (D.cur.D.prime_power_vanishing.box_sum_over_finite_set q) / ((D.cur.k : ℝ) * (D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal : ℝ)) := by
    rw [matrix_step_function_data_structure.def_height_bounds_and_constructions_2, reduction_data_field_valuation_galois.scaled_section_norm, reduction_data_field_valuation_galois.specialization_eq_scaled_section_coefficient_bounds_3 _ _ hq]
  have h_main_bound_2 : p_adic_norm_formula (w.field_map p x) = p_adic_norm_formula x := (masking_structure.map_preserves_lattice_configuration_box_element_3 _ p x).2
  rw [hξ, h_main_bound_2]
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hβ : 0 < g.β := g.beta_pos_x
  have h_key_result_3 : g.β ≤ D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := D.signed_divisors.beta_le_complexity
  have h_poly_coeff_nonneg : 0 < D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := lt_of_lt_of_le hβ h_key_result_3
  have h_chart_def : ((D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal : ℝ)) = D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := Real.coe_toNNReal _ h_poly_coeff_nonneg.le
  have hk : (1 : ℝ) ≤ D.cur.k := by
    rw [D.cur.hk]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h1 : p_adic_norm_formula (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.prime_power_vanishing.box_sum_over_finite_set q).is_rat_of) ≤ p_adic_norm_formula (D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x) + g.β / sc.T ^ 9 := by
    unfold p_adic_norm_formula
    have h2 := dist_triangle (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.prime_power_vanishing.box_sum_over_finite_set q).is_rat_of) (D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x) 0
    linarith
  rw [normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.norm_smul_nnreal, h_chart_def] at h1
  push_cast at h1
  have hsq : p_adic_norm_formula (D.cur.D.prime_power_vanishing.box_sum_over_finite_set q) ≤ p_adic_norm_formula (D.cur.D.prime_power_vanishing.box_sum_over_finite_set q).is_rat_of + |(D.cur.D.prime_power_vanishing.box_sum_over_finite_set q).step_mean| := by
    unfold p_adic_norm_formula
    rw [← entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_reduction_relation.dist_eq_abs_val (W := w.W) (D.cur.D.prime_power_vanishing.box_sum_over_finite_set q)]
    have := dist_triangle (D.cur.D.prime_power_vanishing.box_sum_over_finite_set q) (D.cur.D.prime_power_vanishing.box_sum_over_finite_set q).is_rat_of 0
    rw [dist_comm (D.cur.D.prime_power_vanishing.box_sum_over_finite_set q) (D.cur.D.prime_power_vanishing.box_sum_over_finite_set q).is_rat_of] at this
    linarith
  have hF0 : 0 ≤ p_adic_norm_formula (D.cur.D.prime_power_vanishing.box_sum_over_finite_set q) := dist_nonneg
  have hm := D.cur.mean q hq
  rw [h_chart_def]
  have hc0 : 0 ≤ p_adic_norm_formula (D.cur.D.prime_power_vanishing.box_sum_over_finite_set q).is_rat_of := dist_nonneg
  have quadratic_form_real_part_nonnegativity : 0 ≤ p_adic_norm_formula x := dist_nonneg
  generalize p_adic_norm_formula (D.cur.D.prime_power_vanishing.box_sum_over_finite_set q) = F at hsq hF0 ⊢
  generalize p_adic_norm_formula (D.cur.D.prime_power_vanishing.box_sum_over_finite_set q).is_rat_of = c at hsq h1 hc0
  generalize (D.cur.D.prime_power_vanishing.box_sum_over_finite_set q).step_mean = μ at hsq hm
  generalize p_adic_norm_formula x = n at h1 quadratic_form_real_part_nonnegativity ⊢
  generalize (D.cur.k : ℝ) = K at hk h1 hm ⊢
  generalize D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function = A at h_key_result_3 h_poly_coeff_nonneg h1 ⊢
  have hK0 : 0 < K := by linarith
  have he0 : 0 < (sc.T ^ 9)⁻¹ := by positivity
  have h_exp_nonneg_2 : sc.T ^ (-8 : ℤ) = sc.T * (sc.T ^ 9)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]; field_simp
  have he1 : (sc.T ^ 9)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h_growth_bound_7 : g.β / sc.T ^ 9 ≤ A * (sc.T ^ 9)⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right h_key_result_3 he0.le
  have beta_bound_2 : g.β / sc.T ^ 100 ≤ A * (sc.T ^ 9)⁻¹ :=
    le_trans (div_le_div_of_nonneg_left hβ.le (by positivity)
      (pow_le_pow_right₀ (by linarith) (by norm_num))) h_growth_bound_7
  generalize (sc.T ^ 9)⁻¹ = e at he0 h_exp_nonneg_2 he1 h_growth_bound_7 beta_bound_2
  have hc1 : c ≤ K * A * (n + e) := by
    have h3 : c = K * (K⁻¹ * c) := by field_simp
    rw [h3]
    have h4 : K⁻¹ * c ≤ A * (n + e) := by nlinarith
    calc K * (K⁻¹ * c) ≤ K * (A * (n + e)) := mul_le_mul_of_nonneg_left h4 hK0.le
      _ = K * A * (n + e) := by ring
  have hμ1 : |μ| ≤ K * A * e := by
    calc |μ| ≤ K * g.β / sc.T ^ 100 := hm
      _ = K * (g.β / sc.T ^ 100) := by ring
      _ ≤ K * (A * e) := mul_le_mul_of_nonneg_left beta_bound_2 hK0.le
      _ = K * A * e := by ring
  have hS : 0 < K * A := by positivity
  rw [div_pow, div_le_iff₀ (by positivity), h_exp_nonneg_2]
  have hu : F ^ 2 ≤ (K * A) ^ 2 * (n + 2 * e) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hF0 (by nlinarith) 2
  have v_le_bound_expr : (n + 2 * e) ^ 2 ≤ n ^ 2 + (n + 1) * (sc.T * e) := by
    nlinarith [mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ n * e),
      mul_le_mul_of_nonneg_right hT he0.le]
  nlinarith [mul_le_mul_of_nonneg_left v_le_bound_expr (by positivity : 0 ≤ (K * A) ^ 2)]

theorem height_squared_inequality (u : 𝓞 L) (hu : ∀ v', D.signed_divisors.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : saturation_set → 𝓞 L) (v_bound : Loc V₀)
    (hpr : probability_x (fun o => V₀ o ≠ D.signed_divisors.V none o + u * D.signed_divisors.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.good_reduction_element sc D.signed_divisors.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (D.signed_divisors.U γ)) x) :
    p_adic_norm_formula D.def_height_bounds_and_constructions_2 ^ 2 ≤ p_adic_norm_formula (w.field_map p x) ^ 2 + (p_adic_norm_formula (w.field_map p x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hq : ((((D.signed_divisors.τ • u : 𝓞 L)) : L), (1 : L)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  exact D.height_sq_bound_from_distance _ hq x (D.cur.h_house_bound_9 u hu hh V₀ v_bound hpr x hx)

theorem height_bound_under_swap (x : w.W.M.F)
    (hx : w.good_reduction_element sc (D.signed_divisors.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.signed_divisors.τ) (some (.inr ()), D.signed_divisors.τ)) D.signed_divisors.V x) :
    p_adic_norm_formula D.def_height_bounds_and_constructions_2 ^ 2 ≤ p_adic_norm_formula (w.field_map p x) ^ 2 + (p_adic_norm_formula (w.field_map p x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hq : ((1 : L), (0 : L)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  exact D.height_sq_bound_from_distance _ hq x (D.cur.galois_approx_bound_4 x hx)

end matrix_step_function_data_structure

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds
