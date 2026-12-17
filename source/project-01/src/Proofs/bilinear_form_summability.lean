import Proofs.box_convolution_bounds_2

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.Box
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace bilinear_summability_upper_bound

theorem nonneg_three_step_matrix_construction_2 (A : masking_structure) (ℓ : Nat.Primes) (y z : A.M.F) : 0 ≤ A.B.mod_index ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

theorem summable_log_times (eq : box_index_step_function) (fin : box_index_contour_integral) {A : masking_structure} {y z : A.M.F} {R : ℕ} (fin_rank_congruence : A.finite_step_range_condition y)
    (weighted_homogeneous_sum_height_bounds : A.finite_step_range_condition z) (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.mod_index ℓ y z := by
  simp only [eq A _ y z R hy hz, Finset.mul_sum]
  exact summable_sum fun i _ => (fin A y z R i fin_rank_congruence weighted_homogeneous_sum_height_bounds hy hz).2

theorem integral_equals_discrete_sum {A : masking_structure} {y : A.M.F} {R : ℝ} (hy : step_function_is_staircase y 1 R) {r : ℕ} (hr : R ≤ r) :
    ∫ a, A.degree_2 (y.step a) = 1 * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, A.degree_2 (y.step (i * 1)) :=
  step_function_is_staircase.integral_discretization one_pos hy A.degree_2 A.degree_bot_eq_zero_height_and_prime_bounds_2 A.degree_top_eq_zero_height_and_prime_bounds_2 (by rwa [mul_one])

theorem bilinear_sum_upper_bound (merge : modular_lattice_convolution.index_well_definedness) (sup : matrix_valuation_lattice_height.submodular_like_inequality) {A : masking_structure} {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (fin_rank_congruence : A.finite_step_range_condition y) (weighted_homogeneous_sum_height_bounds : A.finite_step_range_condition z) (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) :
    ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.mod_index ℓ y z ≤
      A.D y + A.D z - A.D (y ⊞₂ z) + 96 * R * Real.log (2 * R) := by
  have my : step_function_is_staircase y 1 R := bounded_iff.2 hy
  have substitution_preserves_property : step_function_is_staircase z 1 R := bounded_iff.2 hz
  have h := merge A one_pos (by exact_mod_cast hR) fin_rank_congruence weighted_homogeneous_sum_height_bounds my substitution_preserves_property A.degree_2 A.degree_bot_eq_zero_height_and_prime_bounds_2 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => sup A S S' hS hS'
  have hfl : ⌊(R : ℝ) / 1⌋₊ = R := by rw [div_one, Nat.floor_natCast]
  rw [hfl, Finset.sum_add_distrib, div_one] at h
  have alg_independent_y := integral_equals_discrete_sum my (r := R) le_rfl
  have pair_to_vector_embedding := integral_equals_discrete_sum substitution_preserves_property (r := R) le_rfl
  have h_integral_eq_sum := integral_equals_discrete_sum (my.box one_pos substitution_preserves_property) (r := 2 * R) (by push_cast; linarith)
  push_cast at h_integral_eq_sum
  simp only [masking_structure.D, alg_independent_y, pair_to_vector_embedding, h_integral_eq_sum]
  linarith

end bilinear_summability_upper_bound

open bilinear_summability_upper_bound in
theorem box_merge_sup_eq_fin_result (merge : modular_lattice_convolution.index_well_definedness) (sup : matrix_valuation_lattice_height.submodular_like_inequality) (eq : box_index_step_function)
    (fin : box_index_contour_integral) : bilinear_summability_upper_bound := by
  intro A y z R hR fin_rank_congruence weighted_homogeneous_sum_height_bounds hy hz
  refine ⟨fun ℓ => nonneg_three_step_matrix_construction_2 A ℓ y z, fun s => ?_⟩
  have hs := (summable_log_times eq fin fin_rank_congruence weighted_homogeneous_sum_height_bounds hy hz).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (nonneg_three_step_matrix_construction_2 A ℓ y z)
  have ht := bilinear_sum_upper_bound merge sup hR fin_rank_congruence weighted_homogeneous_sum_height_bounds hy hz
  have nonvanishing_log_representation : 0 ≤ (R : ℝ) * Real.log (2 * R) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by have : (1 : ℝ) ≤ R := (by exact_mod_cast hR); linarith))
  simp only [mul_comm (A.B.mod_index _ y z)]
  nlinarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.Box
