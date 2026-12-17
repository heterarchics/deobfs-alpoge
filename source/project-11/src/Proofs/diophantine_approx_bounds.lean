import Proofs.elliptic_mass_height
import Proofs.eventually_node_condition
import Proofs.degree_error_decomposition
import Proofs.height_prime_eventual_bound
import Proofs.padic_val_energy_bounds
import Proofs.padic_matrix_height_bounds_2
import Proofs.height_prime_bounds
import Proofs.height_prime_bound_eventually
import Proofs.sl3_generators
import Proofs.submodule_height_bounds
import Proofs.matrix_determinant_entropy
import Proofs.sieve_property_d_bounds
import Proofs.diophantine_height_bounds

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds
open entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace entropy_structure
open entropy_decomposition_determinant.entropy_structure
variable {A : adelic_structure} (d : entropy_structure A)
theorem _root_.multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds.diophantine_approx_bound_from_C0 {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (indicator_nnreal_module_map_teichmuller :
    d.sieve_decomposition_property C₀)
    (hC : 16 * C₀ + 416 ≤ C) : d.node_condition C := by
  intro k E p hp
  exact ⟨adelic_structure.mass_le_height_of_rational_point E.tomatrix_step_function_data_structure E.fin (sieve_approximation_bounds.nonzero_mod_p_eventually ℚ hp),
      sieve_approximation_bounds.degree_and_error_decomposition d E h₀ indicator_nnreal_module_map_teichmuller hC hp⟩


theorem _root_.multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds.diophantine_approx_bound_C90 {C : ℝ} (hC : 16 * 90 + 416 ≤
    C) : d.node_condition C :=
  multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds.diophantine_approx_bound_from_C0 d (h₀ := by norm_num)
      (indicator_nnreal_module_map_teichmuller := multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds.property_d_under_90_bound_b d
      (le_refl (90 : ℝ))) hC


theorem _root_.multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds.diophantine_approx_relax_C0_plus_96 {C₀ C : ℝ} (hC₀ :
    d.sieve_decomposition_property C₀)
    (hC : C₀ + 96 ≤ C) : d.auxiliary_condition_height_and_prime_bounds C := by
  intro k E h₀
  exact ⟨padic_matrix_height_bounds.prime_sum_coefficient E, padic_matrix_height_bounds.prime_sum_coefficient_nonneg E, padic_matrix_height_bounds.prime_log_sum_refined_bound d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => padic_matrix_height_bounds.padic_val_mass_inequality d E ℓ h₀ hu hoff fin hz⟩


theorem _root_.multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds.diophantine_approx_bound_90_plus_96 {C : ℝ} (hC : 90 + 96 ≤
    C) : d.auxiliary_condition_height_and_prime_bounds C :=
  multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds.diophantine_approx_relax_C0_plus_96 d (hC₀ :=
      multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds.property_d_under_90_bound_b d
      (le_refl (90 : ℝ))) hC


theorem _root_.multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds.diophantine_approx_combined_bound {C₁ C₂ C₃ C : ℝ} (star :
    d.main_inequality_property_height_and_prime_bounds C₁)
    (hC₁ : 0 ≤ C₁) (indicator_nnreal_module_map_teichmuller : d.mass_height_inequality_conjecture C₂) (hC₂ : 0 ≤ C₂) (nd_coeff_result : 0 ≤ C₃)
    (h_entropy_bound_4 : ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R → 1 ≤ |x| →
      d.entropy_adjusted_by_matrix (adelic_structure.step_submodule_from_function z R) (power_matrix_unit_fin x R) ≤ z.step_mean * Real.log |(x : ℝ)| + C₃ * R ^ 2 *
          Real.log (2 * R)) (hC : C₁ + 8 * C₂ + 2 * C₃ + 329 ≤ C) : d.descent_inequality C := by
  intro a b c E R₀ R₁ ν ha hab add frobenius_composition hR₀ hR₁
    fin range prodLift_x off
  have h : eisenstein_lattice_construction.four_distinct_indices a b c E R₀ R₁ ν := ⟨ha, hab, add, frobenius_composition, hR₀, hR₁, fin, range, prodLift_x, off⟩
  have total_rank_sum := h.total_rank_sum
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2
                                                 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have sub_fin_succ := h_entropy_bound_4 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at sub_fin_succ
  have above := h.gen_set_at_j d star
  have below := h.interval_index_set d sub_fin_succ
  have sections := indicator_nnreal_module_map_teichmuller h.weighted_cardinality ν (2 * E.total_rank_sum) (by rw [h.rank_three_degree_equals_three_R0]; omega)
  simp only [eisenstein_lattice_construction.four_distinct_indices.weighted_cardinality, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.degree_plus_weighted_log ν (h.weighted_cardinality.step_infimum_submodule (2 * E.total_rank_sum)) at sections
  have m₁ := eisenstein_lattice_construction.bound_log_quadratic (m := 2 * E.total_rank_sum + 2 * R₁) (n := E.total_rank_sum) (by omega) (by nlinarith)
  have m₂ := eisenstein_lattice_construction.bound_log_quadratic (m := 4 * R₀ + 3) (n := E.total_rank_sum) (by omega) (by nlinarith)
  have m₃ := eisenstein_lattice_construction.bound_log_quadratic (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.total_rank_sum + 2 * R₁)) (n := E.total_rank_sum)
      (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.total_rank_sum := by exact_mod_cast (by omega : R₀ ≤ E.total_rank_sum)
  have n₁ : (R₁ : ℝ) ≤ E.total_rank_sum := by exact_mod_cast (by omega : R₁ ≤ E.total_rank_sum)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  generalize (E.total_rank_sum : ℝ) = n at *
  have hn : 1 ≤ n := r₀.trans n₀
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀ : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
  have l₁ : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have l₂ : Real.log (2 * (2 * n)) ≤ 2 * Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃ : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * n) = L at *
  have hL : 0 ≤ L := two.trans l₀
  have box_set : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * entropy_bound_m (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := nonneg_entropy_decomposition_determinant_3 (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left box_set hC₁
  have e₆ := mul_le_mul_of_nonneg_left box_set hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith


theorem _root_.multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds.diophantine_approx_combined_concrete {C : ℝ} (hC : 200 + 8 * 90
    + 2 * 160 + 329 ≤ C) :
    d.descent_inequality C :=
  multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds.diophantine_approx_combined_bound d (star :=
      multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds.d_property_for_large_C_diophantine_approx_constants d
      (le_refl (200 :
          ℝ))) (hC₁ := by norm_num) (indicator_nnreal_module_map_teichmuller := multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds.property_d_under_90_bound_a d
                                        (le_refl (90 : ℝ)))
      (hC₂ := by norm_num) (nd_coeff_result := by norm_num)
    (h_entropy_bound_4 := fun _ _ _ hfin hz hx => entropy_matrix_height_bounds.determinant_main_bound d hfin hz hx) hC

end entropy_structure
end multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds
