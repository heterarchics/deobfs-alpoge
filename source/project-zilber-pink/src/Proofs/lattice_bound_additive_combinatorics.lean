module

public import Proofs.linear_form_bound
public import Proofs.discriminant_quadratic_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

variable {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes)

theorem main_lattice_bound_additive_combinatorics_sieve {k : ℕ} (hk : 1 ≤ k) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) (h_step_filtration : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M (k + 1)) (p_adic_valuation_bound_spectral_decomposition_core : ZMod P → matrix_step_filtration_foundations.matrix_step_function_data_structure A.M (k + 1))
    (hgi : ∀ w : Fin k, h_step_filtration.g w.castSucc = D.g w) (hzi : ∀ w : Fin k, h_step_filtration.z w.castSucc = D.z w)
    (h_ev_eq_2 : ∀ w : Fin k, h_step_filtration.R w.castSucc = D.R w)
    (coeff_eval_eq : ∀ v (w : Fin k), (p_adic_valuation_bound_spectral_decomposition_core v).g w.castSucc = D.g w) (evaluation_degree_bound_weighted_homogeneity_evaluation_integrality : ∀ v (w : Fin k), (p_adic_valuation_bound_spectral_decomposition_core v).z w.castSucc = D.z w)
    (mul_inv_cancel_3 : ∀ v (w : Fin k), (p_adic_valuation_bound_spectral_decomposition_core v).R w.castSucc = D.R w)
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ) (h_theta_le_bound : θ ≤ 1)
    (h_ratio_in_oval : (hi / lo : ℝ) ≤ ((P : ℕ) : ℝ) * (1 - θ)) {T₀ union_finset F₁ : A.M.F} (F₂ : ZMod P → A.M.F)
    (u : ZMod P → ℤ) (hu : ∀ v, ((u v : ℤ) : ZMod P) = v) (hT : A.field_map P T₀ ⊞₂ A.field_map P union_finset = 0)
    (hF : ∀ v, A.field_map P F₁ ⊞₂ A.field_map P (F₂ v) = A.field_map P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : ZMod P → A.M.F) (hy : is_step_function_matrix_step_filtration_foundations y R) (hx : ∀ v, is_step_function_matrix_step_filtration_foundations (x v) R)
    (h_last_map : h_step_filtration.g (Fin.last k) = one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) (h_place_bound_2 : h_step_filtration.z (Fin.last k) = y)
    (coeff_bound_3 : h_step_filtration.R (Fin.last k) = R)
    (hgl : ∀ v, (p_adic_valuation_bound_spectral_decomposition_core v).g (Fin.last k) = foldr_update (u v)) (h_eval_vanishes : ∀ v, (p_adic_valuation_bound_spectral_decomposition_core v).z (Fin.last k) = x v)
    (radius_bound_2 : ∀ v, (p_adic_valuation_bound_spectral_decomposition_core v).R (Fin.last k) = R)
    {δ : ℝ} (h_directed : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ)
    {bounded_integer_matrix_independent_structure D₁ m₁ m₂ err : ℝ} (h_sum_bound_4 : 0 ≤ err)
    (hz : ∀ w, (k : ℝ) ^ 2 * p_adic_norm_formula (D.z w) ^ 2 ≤ (k : ℝ) ^ 2 * bounded_integer_matrix_independent_structure + err)
    (hh : (k : ℝ) ^ 2 * bounded_integer_matrix_independent_structure - 2 * k * D₁ - err ≤ p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2)
    (hinf : 2 * k * (hi * m₁ + D₁) - err ≤ p_adic_norm_formula (h_step_filtration.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 - p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2)
    (boolean_component_weight : ∀ v, 2 * k * lo * m₂ - err ≤ p_adic_norm_formula ((p_adic_valuation_bound_spectral_decomposition_core v).prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 - p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2)
    (hb : -(k * hi * (m₁ + m₂)) - err ≤ hi * ∑ w, fin_sum_inclusion (D.z w) union_finset)
    (h_y_pow_ne_zero : p_adic_norm_formula y ^ 2 ≤ err) (hxn : ∀ v, p_adic_norm_formula (x v) ^ 2 ≤ err) (hδ : δ * p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ≤ err)
    (v : ZMod P) :
    integrated P D.prime_power_vanishing v q ≤ (1 + 1 / θ) * (5 * (1 + (hi / lo : ℝ)) * err) := by
  have hp : ((0 : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have h_log_ratio : (0 : ℝ) < lo := by exact_mod_cast hlo
  have log_ratio_bound_snd : (0 : ℝ) < hi := lt_of_lt_of_le h_log_ratio (by exact_mod_cast hlh)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have transfer_prop_a : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  set r := p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) with h_r_def
  have h_descent_approx : 0 ≤ bounded_integer_matrix_independent_structure + err / (k : ℝ) ^ 2 := by
    have h0 := hz ⟨0, hk⟩
    have : 0 ≤ (k : ℝ) ^ 2 * bounded_integer_matrix_independent_structure + err := le_trans (by positivity) h0
    have : 0 ≤ ((k : ℝ) ^ 2 * bounded_integer_matrix_independent_structure + err) / (k : ℝ) ^ 2 := div_nonneg this transfer_prop_a.le
    calc (0 : ℝ) ≤ ((k : ℝ) ^ 2 * bounded_integer_matrix_independent_structure + err) / (k : ℝ) ^ 2 := this
      _ = bounded_integer_matrix_independent_structure + err / (k : ℝ) ^ 2 := by field_simp
  have hζ : ∀ w, p_adic_norm_formula (D.z w) ≤ Real.sqrt (bounded_integer_matrix_independent_structure + err / (k : ℝ) ^ 2) := by
    intro w
    have h1 : p_adic_norm_formula (D.z w) ^ 2 ≤ bounded_integer_matrix_independent_structure + err / (k : ℝ) ^ 2 := by
      have h2 := hz w
      calc p_adic_norm_formula (D.z w) ^ 2 = ((k : ℝ) ^ 2 * p_adic_norm_formula (D.z w) ^ 2) / (k : ℝ) ^ 2 := by field_simp
        _ ≤ ((k : ℝ) ^ 2 * bounded_integer_matrix_independent_structure + err) / (k : ℝ) ^ 2 := by gcongr
        _ = bounded_integer_matrix_independent_structure + err / (k : ℝ) ^ 2 := by field_simp
    have h3 := Real.abs_le_sqrt h1
    rwa [abs_of_nonneg (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _)] at h3
  have eigenvalue_equation_for_P_e := discriminant_bound_quarter_sq D hζ hp
  rw [Real.sq_sqrt h_descent_approx] at eigenvalue_equation_for_P_e
  have h_c_bound_2 : D.prime_power_vanishing.digit_weighted_with_piecewise_gamma ≤ k * D₁ + err := by
    have : (k : ℝ) ^ 2 * (bounded_integer_matrix_independent_structure + err / (k : ℝ) ^ 2) = (k : ℝ) ^ 2 * bounded_integer_matrix_independent_structure + err := by field_simp
    rw [this] at eigenvalue_equation_for_P_e
    nlinarith [hh]
  have hci := discriminant_increment_inequality D h_step_filtration hgi hzi h_ev_eq_2 hp
  rw [h_last_map, h_place_bound_2, coeff_bound_3] at hci
  have h₁ : (k : ℝ) * hi * m₁ - 5 * err / 2 ≤ D.prime_power_vanishing.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y R - D.prime_power_vanishing.digit_weighted_with_piecewise_gamma := by
    nlinarith [hci, hinf, h_y_pow_ne_zero, h_c_bound_2]
  have h₂ : ∀ w, (k : ℝ) * lo * m₂ - 3 * err / 2 ≤ D.prime_power_vanishing.local_energy_density (foldr_update (u w)) (x w) R := by
    intro w
    have h_s_c_ne_zero := discriminant_increment_inequality D (p_adic_valuation_bound_spectral_decomposition_core w) (coeff_eval_eq w) (evaluation_degree_bound_weighted_homogeneity_evaluation_integrality w) (mul_inv_cancel_3 w) hp
    rw [hgl w, h_eval_vanishes w, radius_bound_2 w] at h_s_c_ne_zero
    nlinarith [h_s_c_ne_zero, boolean_component_weight w, hxn w]
  have hb' : -((k : ℝ) * (m₁ + m₂) + err / hi) ≤ ∑ w, fin_sum_inclusion (D.z w) union_finset := by
    have : -((k : ℝ) * (m₁ + m₂) + err / hi) = (-(k * hi * (m₁ + m₂)) - err) / hi := by
      field_simp
      ring
    rw [this, div_le_iff₀ log_ratio_bound_snd]
    linarith [hb]
  have key := sum_bound_final P D hlo hlh hθ h_theta_le_bound h_ratio_in_oval F₂ u hu hT hF hq x hy hx h_directed hxd h₁ h₂ hb' le_rfl v
  have h_theta_4 : 0 ≤ 1 + 1 / θ := by positivity
  have hq' : (0 : ℝ) ≤ (hi / lo : ℝ) := by positivity
  have ho : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) - ((k : ℝ) * hi * m₁ - 5 * err / 2) -
      (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 3 * err / 2) + (1 + (hi / lo : ℝ)) * δ * r ≤
      5 * (1 + (hi / lo : ℝ)) * err := by
    have e1 : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) = k * hi * (m₁ + m₂) + err := by
      field_simp
    have e2 : (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 3 * err / 2) = k * hi * m₂ - (hi / lo : ℝ) * (3 * err / 2) := by
      field_simp
    rw [e1, e2]
    have : (1 + (hi / lo : ℝ)) * δ * r ≤ (1 + (hi / lo : ℝ)) * err := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ (by positivity)
    nlinarith [this, hq', h_sum_bound_4]
  calc integrated P D.prime_power_vanishing v q ≤ (1 + 1 / θ) * max _ 0 := key
    _ ≤ (1 + 1 / θ) * (5 * (1 + (hi / lo : ℝ)) * err) := by
      apply mul_le_mul_of_nonneg_left _ h_theta_4
      exact max_le ho (by positivity)

end additive_combinatorics_sieve
