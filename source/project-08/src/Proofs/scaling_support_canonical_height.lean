module
public import Proofs.sigma_four_lattice_decomp

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition

open Real

namespace scaling_support_bound

theorem scaling_support_lower_bound (d p : ℕ) {h : ℝ} (hh : 0 ≤ h) : (10 : ℝ) ^ 8 ≤ loc_scale d h p := by
  unfold loc_scale
  have hp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
  have : 0 ≤ (10 : ℝ) ^ 4 * d * (h + Real.log p + 1) := by positivity
  linarith

end scaling_support_bound

theorem main_theorem_10 : scaling_support_bound := by
  intro p d h _ hh hlt
  have z_sub_x_ne_zero := scaling_support_bound.scaling_support_lower_bound d p (h := h) hh
  have h2 : (2 : ℝ) ≤ loc_scale d h p := le_trans (by norm_num) z_sub_x_ne_zero
  have house_pow_le_pow_house : loc_scale d h p ≤ loc_scale d h p ^ 30 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have hp : (2 : ℝ) < p := by linarith
  refine ⟨?_, h2⟩
  have : 2 < p := by exact_mod_cast hp
  omega

end valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition
