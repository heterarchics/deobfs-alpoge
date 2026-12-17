import Proofs.sieve_height_bounds
import Proofs.q_power_monotonicity_3

open scoped NNReal BigOperators
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

private theorem prime_sum_scaling {g : Nat.Primes → ℝ} {X : ℝ} (h : is_admissible_log_weight g X) {k : ℝ}
    (hk : 0 ≤ k) : is_admissible_log_weight (fun ℓ => k * g ℓ) (k * X) := by
  refine ⟨fun P => mul_nonneg hk (h.1 P), fun s => ?_⟩
  calc ∑ P ∈ s, k * g P * Real.log (P : ℕ) = k * ∑ P ∈ s, g P * Real.log (P : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ k * X := mul_le_mul_of_nonneg_left (h.2 s) hk

private theorem prime_sum_monotone {g : Nat.Primes → ℝ} {X X' : ℝ} (h : is_admissible_log_weight g X) (hX : X ≤ X') :
    is_admissible_log_weight g X' :=
  ⟨h.1, fun s => (h.2 s).trans hX⟩

theorem lift_preserves_property_d_sieve_bilinear_intersection_axioms : lift_preservation_implies_sieve := by
  intro mk A n S y y' hy hy'
  obtain ⟨successor_x, ly, dyadic_divisibility⟩ := hy
  obtain ⟨h_exists_3, h_triple_obtain, hy_third_component⟩ := hy'
  have hc := S.f_prime_additive.nonneg
  have hR : (1 : ℝ) ≤ S.cubic_rational_function_identity := by exact_mod_cast S.one_le
  have hη := S.h_eta_pos_3
  obtain ⟨hcol, hdist, hip⟩ := S.f_prime_additive.box.box y y' S.cubic_rational_function_identity S.one_le successor_x h_exists_3 ly h_triple_obtain
  have zero_pos_def := A.D_nonneg_witness_weighted_valuation successor_x
  have h_degree_bounds_2 := A.D_nonneg_witness_weighted_valuation h_exists_3
  have h_degree_bounds := A.D_nonneg_witness_weighted_valuation (successor_x.box h_exists_3)
  have nonvanishing_log_representation : Real.log (2 * S.cubic_rational_function_identity) ≤ 2 * S.cubic_rational_function_identity :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have filter_eval_clear_denominator : S.c₀ * S.cubic_rational_function_identity * Real.log (2 * S.cubic_rational_function_identity) ≤ S.entropy_bound_m := by
    calc S.c₀ * S.cubic_rational_function_identity * Real.log (2 * S.cubic_rational_function_identity) ≤ S.c₀ * S.cubic_rational_function_identity * (2 * S.cubic_rational_function_identity) := by gcongr
      _ = S.entropy_bound_m := by rw [algebraic_cocycle_data.entropy_bound_m]; ring
  have h_entropy_nonneg : 0 ≤ S.entropy_bound_m := by rw [algebraic_cocycle_data.entropy_bound_m]; positivity
  have hX : is_admissible_log_weight (fun ℓ => A.B.vec_single_of_vanishing ℓ y y') (2 * S.data_structure_height_bounds_and_theta_series_approximation + S.entropy_bound_m) := prime_sum_monotone hcol (by linarith)
  have hempty := hcol.2 ∅
  rw [Finset.sum_empty] at hempty
  refine ⟨by linarith, div_nonneg (by linarith) hη.le, ?_⟩
  have z_sub_x_ne_zero : 0 < 8 * (S.cubic_rational_function_identity : ℝ) * S.η := by positivity
  have h4 : 0 < 4 * (S.cubic_rational_function_identity : ℝ) * S.η := by positivity
  have m₁ := (mk S).of_prime hX hη
  have m₂ := (mk S).ae_bound hdist (prime_sum_scaling hX (k := 8 * S.cubic_rational_function_identity) (by positivity)) z_sub_x_ne_zero
  have m₃ := (mk S).ae_bound hip (prime_sum_scaling hX (k := 4 * S.cubic_rational_function_identity) (by positivity)) h4
  refine (mk S).mono ((mk S).and m₁ ((mk S).and m₂ m₃)) ?_ fun P _ ⟨c₁, c₂, c₃⟩ => ?_
  · have e₈ : 2 * (8 * S.cubic_rational_function_identity * (2 * S.data_structure_height_bounds_and_theta_series_approximation + S.entropy_bound_m)) / (8 * S.cubic_rational_function_identity * S.η) =
        2 * (2 * S.data_structure_height_bounds_and_theta_series_approximation + S.entropy_bound_m) / S.η := by
      field_simp
    have e₄ : 2 * (4 * S.cubic_rational_function_identity * (2 * S.data_structure_height_bounds_and_theta_series_approximation + S.entropy_bound_m)) / (4 * S.cubic_rational_function_identity * S.η) =
        2 * (2 * S.data_structure_height_bounds_and_theta_series_approximation + S.entropy_bound_m) / S.η := by
      field_simp
    rw [e₈, e₄, algebraic_cocycle_data.sieve_constant, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  · have pred_trace : S.transpose_2 ^ 2 = 8 * (S.cubic_rational_function_identity : ℝ) * S.η := Real.sq_sqrt z_sub_x_ne_zero.le
    have h_sqrt_nonneg_4 : 0 ≤ S.transpose_2 := Real.sqrt_nonneg _
    have d₀ := dist_nonneg (x := A.field_map P y) (y := A.field_map P y')
    have d₁ := dist_nonneg (x := y) (y := y')
    have c₃' := c₃
    simp only [normed_smul_metric_space.fin_sum_inclusion, masking_structure.map_preserves_lattice_configuration_box_element_4] at c₃'
    refine ⟨c₁, ?_, ?_, by linarith⟩
    · exact (le_abs_self _).trans (Real.abs_le_sqrt c₂)
    · have hsq : dist y y' ^ 2 ≤ dist (A.field_map P y) (A.field_map P y') ^ 2 + S.transpose_2 ^ 2 := by linarith
      nlinarith [mul_nonneg d₀ h_sqrt_nonneg_4]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
