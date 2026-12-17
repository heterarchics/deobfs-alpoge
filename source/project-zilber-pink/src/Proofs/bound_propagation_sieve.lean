module

public import Proofs.sieve_mass_height_bound
public import Proofs.eventually_node_condition
public import Proofs.degree_sieve_bound
public import Proofs.eventual_height_prime_bounds
public import Proofs.step_function_measure_bounds
public import Proofs.padic_matrix_height_bounds_2
public import Proofs.elliptic_height_prime_bounds
public import Proofs.sieve_log_inequality
public import Proofs.eisenstein_lattice_construction
public import Proofs.height_sublattice_bounds
public import Proofs.submodule_distance_matrix
public import Proofs.lower_bound_thresholds
public import Proofs.height_prime_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace entropy_structure
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)
theorem _root_.bounded_height_framework.E.gaussian_moment_pi_bound.degree_constant_lower_bound {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (indicator_nnreal_module_map_teichmuller : d.sieve_decomposition_property C₀) (hC : 16 * C₀ + 416 ≤ C) : d.node_condition C := by
  intro k E p hp
  exact ⟨matroid_structure_entropy_decomposition_determinant_3.mass_evaluation_preserves_property E.tomatrix_step_function_data_structure E.fin (sieve_approximation_bounds.nonvanishing_mod_p_eventually ℚ hp), sieve_approximation_bounds.degree_bound_with_error_terms d E h₀ indicator_nnreal_module_map_teichmuller hC hp⟩


theorem _root_.bounded_height_framework.E.gaussian_moment_pi_bound.bound_propagation_concrete {C : ℝ} (hC : 16 * 90 + 416 ≤ C) : d.node_condition C :=
  bounded_height_framework.E.gaussian_moment_pi_bound.degree_constant_lower_bound d (h₀ := by norm_num) (indicator_nnreal_module_map_teichmuller := bounded_height_framework.E.gaussian_moment_pi_bound.E_lower_bound_90_alt d (le_refl (90 : ℝ))) hC


theorem _root_.bounded_height_framework.E.gaussian_moment_pi_bound.bound_propagation_offset_96 {C₀ C : ℝ} (hC₀ : d.sieve_decomposition_property C₀) (hC : C₀ + 96 ≤ C) : d.auxiliary_condition_height_and_prime_bounds C := by
  intro k E h₀
  exact ⟨padic_matrix_height_bounds.ratio_P_n_Nprime E, padic_matrix_height_bounds.local_term_nonneg_padic_matrix_height_bounds E, padic_matrix_height_bounds.sum_log_primes_refined_bound d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => padic_matrix_height_bounds.aggregated_inequality d E ℓ h₀ hu hoff fin hz⟩


theorem _root_.bounded_height_framework.E.gaussian_moment_pi_bound.bound_propagation_concrete_96 {C : ℝ} (hC : 90 + 96 ≤ C) : d.auxiliary_condition_height_and_prime_bounds C :=
  bounded_height_framework.E.gaussian_moment_pi_bound.bound_propagation_offset_96 d (hC₀ := bounded_height_framework.E.gaussian_moment_pi_bound.E_lower_bound_90_alt d (le_refl (90 : ℝ))) hC


theorem _root_.bounded_height_framework.E.gaussian_moment_pi_bound.combined_bound_propagation {C₁ C₂ C₃ C : ℝ} (star : d.main_inequality_property_height_and_prime_bounds C₁) (hC₁ : 0 ≤ C₁) (indicator_nnreal_module_map_teichmuller : d.mass_height_inequality_conjecture C₂) (hC₂ : 0 ≤ C₂) (nd_coeff_result : 0 ≤ C₃)
    (h_entropy_bound_5 : ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R → 1 ≤ |x| →
      d.entropy_adjusted_by_matrix (matroid_structure_entropy_decomposition_determinant_3.step_submodule_from_function z R) (power_matrix_unit_fin x R) ≤ z.step_mean * Real.log |(x : ℝ)| + C₃ * R ^ 2 * Real.log (2 * R)) (hC : C₁ + 8 * C₂ + 2 * C₃ + 329 ≤ C) : d.descent_inequality C := by
  intro a b c E R₀ R₁ ν ha hab add distance_bound_for_approximants_probabilistic_independence_bounds hR₀ hR₁
    fin range row_at_label off
  have h : eisenstein_lattice_construction.four_distinct_indices a b c E R₀ R₁ ν := ⟨ha, hab, add, distance_bound_for_approximants_probabilistic_independence_bounds, hR₀, hR₁, fin, range, row_at_label, off⟩
  have is_real_vector := h.is_real_vector
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have sub_fin_succ := h_entropy_bound_5 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at sub_fin_succ
  have above := h.gen_set_at_j d star
  have below := h.congr_ae_exp d sub_fin_succ
  have sections := indicator_nnreal_module_map_teichmuller h.scaled_cardinality ν (2 * E.is_real_vector) (by rw [h.volume_equals_three_R0]; omega)
  simp only [eisenstein_lattice_construction.four_distinct_indices.scaled_cardinality, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.degree_plus_weighted_log ν (h.scaled_cardinality.atom_collection (2 * E.is_real_vector)) at sections
  have m₁ := eisenstein_lattice_construction.entropy_bound_log_upper (m := 2 * E.is_real_vector + 2 * R₁) (n := E.is_real_vector) (by omega) (by nlinarith)
  have m₂ := eisenstein_lattice_construction.entropy_bound_log_upper (m := 4 * R₀ + 3) (n := E.is_real_vector) (by omega) (by nlinarith)
  have m₃ := eisenstein_lattice_construction.entropy_bound_log_upper (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.is_real_vector + 2 * R₁)) (n := E.is_real_vector) (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.is_real_vector := by exact_mod_cast (by omega : R₀ ≤ E.is_real_vector)
  have n₁ : (R₁ : ℝ) ≤ E.is_real_vector := by exact_mod_cast (by omega : R₁ ≤ E.is_real_vector)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  generalize (E.is_real_vector : ℝ) = n at *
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
  have uniform_ball : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * entropy_bound_m (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := nonneg_something (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left uniform_ball hC₁
  have e₆ := mul_le_mul_of_nonneg_left uniform_ball hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith


theorem _root_.bounded_height_framework.E.gaussian_moment_pi_bound.combined_bound_concrete {C : ℝ} (hC : 200 + 8 * 90 + 2 * 160 + 329 ≤ C) : d.descent_inequality C :=
  bounded_height_framework.E.gaussian_moment_pi_bound.combined_bound_propagation d (star := bounded_height_framework.E.gaussian_moment_pi_bound.property_d_holds_for_large_C d (le_refl (200 : ℝ))) (hC₁ := by norm_num) (indicator_nnreal_module_map_teichmuller := bounded_height_framework.E.gaussian_moment_pi_bound.E_lower_bound_90 d (le_refl (90 : ℝ))) (hC₂ := by norm_num) (nd_coeff_result := by norm_num)
    (h_entropy_bound_5 := fun _ _ _ hfin hz hx => entropy_matrix_height_bounds.distance_log_bound d hfin hz hx) hC

end entropy_structure
end entropy_decomposition_determinant
