module
public import Proofs.weierstrass_curve_bound

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds valuation_height_bounds_4 NumberField Real Module

theorem intermediate_torsion_bound_result : main_torsion_bound_theorem := by
  intro h_weight_le_submodule h_extra_63 h_extra_41 h_3 component_weight_3 h_intro_var_36 h_contradiction_2 A B w_monotone hA hB F _ _ W p hΔ h_span_insert hp hlt
  by_contra h_det_norm_lower_bound
  have hlt' : 1000 * B (60 * finrank ℚ F ^ 2) + A (finrank ℚ F) ^ 600 < p := hlt
  have moller_column_decomposition : 1 ≤ finrank ℚ F := Module.finrank_pos
  have h_bounded_dep_13 : finrank ℚ F ≤ finrank ℚ F ^ 7 := Nat.le_self_pow (by norm_num) _
  have normalized_cross_term := (hA (finrank ℚ F)).1
  have h_val_nonneg : 2 * finrank ℚ F < A (finrank ℚ F) := by
    have : 10 ^ 30 * finrank ℚ F ≤ 10 ^ 30 * finrank ℚ F ^ 7 := Nat.mul_le_mul_left _ h_bounded_dep_13
    omega
  have a_pow_n_minus_one_bound : A (finrank ℚ F) ≤ A (finrank ℚ F) ^ 600 :=
    le_self_pow₀ (by omega) (by norm_num)
  have h5 : 5 ≤ p := by
    have : 10 ^ 30 * 1 ≤ 10 ^ 30 * finrank ℚ F ^ 7 :=
      Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ moller_column_decomposition)
    omega
  obtain ⟨K, _, _, V, hK, h_main_bound⟩ :=
    h_weight_le_submodule B hB F W p hΔ h_span_insert hp h5 (by omega) (by omega) h_det_norm_lower_bound
  exact weierstrass_curve_large_prime_contradiction h_extra_41 h_extra_63 h_3 component_weight_3 h_intro_var_36 h_contradiction_2 w_monotone hA hB V p (finrank ℚ F)
    h_main_bound hp hK hlt'

end valuation_height_bounds_4.entropy_structure
