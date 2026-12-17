module
public import Proofs.scaled_section_valuation
public import Proofs.zeta_valuation_bound
public import Proofs.coefficient_step_bound
public import Proofs.divisor_sum_height_bound

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem volume_ratio_bound (c : step_function_structure_matrix_step_filtration_foundations M) (k : ℕ) (a₀ : ℝ≥0) : (Z.scaled_section_scaled_section_coefficient_bounds c k a₀).sup_value ≤ c.sup_value / ((k : ℝ) * a₀) := by
  rw [Z.scaled_section_valuation]
  exact div_le_div_of_nonneg_right (Z.zeta_valuation_le_original c) (by positivity)

theorem field_transformed_volume_bound (c : step_function_structure_matrix_step_filtration_foundations M) (k : ℕ) (a₀ : ℝ≥0) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (algebraic_closure_zmod P)} (hgx : g.map ι = matrix_from_fin3 x) {y : M.F} {n : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y n) {w : R.F}
    (hw : dist w (Z.field_map y) ≤ 3) {q : ℕ} (hq : 2 * n ≤ q) {Or : ℝ} (hOr : Z.integrated c x q ≤ Or) :
    (c.local_energy_density (toF g) y n - Or - 6 * norm_from_origin (Z.field_specialization_construction c)) / ((k : ℝ) * a₀) ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension x w (Z.scaled_section_scaled_section_coefficient_bounds c k a₀) := by
  have h1 := Z.coefficient_bound_via_matrix c hg hgx hy hq
  have h2 := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z (ξ := Z.field_specialization_construction c) (s := x) (z := Z.field_map y) (z' := w)
  have h3 : dist (Z.field_map y) w ≤ 3 := by rw [dist_comm]; exact hw
  have hn := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (Z.field_specialization_construction c)
  have h4 := mul_le_mul_of_nonneg_right h3 hn
  rw [Z.scaled_section_pairing]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem field_volume_difference_bound (c : step_function_structure_matrix_step_filtration_foundations M) (k : ℕ) (a₀ : ℝ≥0) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (algebraic_closure_zmod P)} (hgx : g.map ι = matrix_from_fin3 x) {y : M.F} {n : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y n) {w : R.F}
    (hw : dist w (Z.field_map y) ≤ 3) :
    (c.local_energy_density (toF g) y n - c.sup_value - 6 * norm_from_origin (Z.field_specialization_construction c)) / ((k : ℝ) * a₀) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension x w (Z.scaled_section_scaled_section_coefficient_bounds c k a₀) - (Z.scaled_section_scaled_section_coefficient_bounds c k a₀).sup_value := by
  have hb := Z.zeta_valuation_plus_sum_le_original c {x} (2 * n)
  rw [Finset.sum_singleton] at hb
  have h1 := Z.coefficient_bound_via_matrix c hg hgx hy (le_refl (2 * n))
  have h2 := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z (ξ := Z.field_specialization_construction c) (s := x) (z := Z.field_map y) (z' := w)
  have h3 : dist (Z.field_map y) w ≤ 3 := by rw [dist_comm]; exact hw
  have hn := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (Z.field_specialization_construction c)
  have h4 := mul_le_mul_of_nonneg_right h3 hn
  rw [Z.scaled_section_pairing, Z.scaled_section_valuation, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem field_sum_volume_bound {m : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M m) (k : ℕ) (a₀ : ℝ≥0) (y : M.F) :
    (∑ v, inner_product_form (D.z v) y) / ((k : ℝ) * a₀) ≤ inner_product_form (Z.scaled_section_scaled_section_coefficient_bounds D.mk_step_function_data k a₀) (martingale_type_via_monotone_linear_growth.c_of_sub_eval (prime_field_construction P) (Z.field_map y)) := by
  have h := Z.divisor_sum_bound_global D y
  rw [scaled_section_scaled_section_coefficient_bounds, normed_smul_metric_space.inner_smul_left_nnreal, div_eq_inv_mul, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
