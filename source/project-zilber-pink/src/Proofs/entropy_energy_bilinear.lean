module
public import Proofs.continuous_lub_selection
public import Proofs.step_function_degree_bounds
import Proofs.lattice_step_functions

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)

theorem bilinear_upper_bound_entropy_energy_bounds {x F : step_function_structure_entropy_decomposition_determinant 𝔏} (hx : x.step_mean = 0) (hF : F.step_mean = 0) {ρ : ℝ≥0} (hρ : 0 < ρ) (a : ℝ≥0) :
    v.b (x ⊞₂ ρ • F) (v.nonunit_iff_valuation_lt_one (a • F)) ≤
      a * (ρ * p_adic_norm_formula F ^ 2 + fin_sum_inclusion x F + p_adic_norm_formula x ^ 2 / (2 * ρ)) := by
  have hm := v.sub_unit_trivial
  have h_one_le_rho_2 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have is_step_fn : (x ⊞₂ ρ • F).step_mean = 0 := by
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hx, hF]; simp
  have haM : (a • F).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hF]; simp
  have hb := (le_abs_self _).trans (v.bilinear_form_bounded_by_norm_times_distance (x ⊞₂ ρ • F) (v.nonunit_iff_valuation_lt_one (a • F)))
  rw [v.dist_projection_to_origin_eq_norm] at hb
  set Y := p_adic_norm_formula (x ⊞₂ ρ • F).is_rat_of with h_y_def_4
  set N := p_adic_norm_formula (a • F).is_rat_of with card_def_2
  have log_height_nonneg_2 : 0 ≤ Y := norm_nonneg_normed_cone_structure_3 _
  have valuation_bound_submodule_2 : 0 ≤ N := norm_nonneg_normed_cone_structure_3 _
  have hF0 : 0 ≤ p_adic_norm_formula F := norm_nonneg_normed_cone_structure_3 _
  have h_bound_plus_kappa : Y ^ 2 = p_adic_norm_formula x ^ 2 + (ρ : ℝ) ^ 2 * p_adic_norm_formula F ^ 2 + 2 * ρ * fin_sum_inclusion x F := by
    rw [h_y_def_4, step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm, is_step_fn, norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure]; ring
  have hN2 : N ^ 2 = ((a : ℝ) * p_adic_norm_formula F) ^ 2 := by
    rw [card_def_2, step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm, haM, norm_smul_nnreal]; ring
  have haF : 0 ≤ (a : ℝ) * p_adic_norm_formula F := mul_nonneg a.2 hF0
  have hN : N = a * p_adic_norm_formula F := by
    nlinarith [sq_nonneg (N - a * p_adic_norm_formula F), sq_nonneg (N + a * p_adic_norm_formula F)]
  have key : Y * p_adic_norm_formula F ≤ Y ^ 2 / (2 * ρ) + ρ * p_adic_norm_formula F ^ 2 / 2 := by
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Y - ρ * p_adic_norm_formula F), h_one_le_rho_2]
  have heq : Y ^ 2 / (2 * ρ) + ρ * p_adic_norm_formula F ^ 2 / 2 = ρ * p_adic_norm_formula F ^ 2 + fin_sum_inclusion x F + p_adic_norm_formula x ^ 2 / (2 * ρ) := by
    rw [h_bound_plus_kappa]; field_simp; ring
  calc v.b (x ⊞₂ ρ • F) (v.nonunit_iff_valuation_lt_one (a • F)) ≤ Y * N := hb
    _ = a * (Y * p_adic_norm_formula F) := by rw [hN]; ring
    _ ≤ a * (Y ^ 2 / (2 * ρ) + ρ * p_adic_norm_formula F ^ 2 / 2) := mul_le_mul_of_nonneg_left key a.2
    _ = _ := by rw [heq]

theorem bilinear_lower_bound_entropy_energy_bounds {F : step_function_structure_entropy_decomposition_determinant 𝔏} (hF : F.step_mean = 0) (ρ a : ℝ≥0) :
    a * ρ * p_adic_norm_formula F ^ 2 ≤ v.b (ρ • F) (v.nonunit_iff_valuation_lt_one (a • F)) := by
  have hm := v.sub_unit_trivial
  have h := (v.inner_product_and_distance_inequality (ρ • F) (a • F)).1
  rw [step_function_structure_entropy_decomposition_determinant.proj_mul_sub hm, bracket_group_invariant, norm_sq_eq_sq_norm, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hF] at h
  nlinarith [h]

end additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
