import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.zeta_zero_sum_growth_bound
import Proofs.analytic_order_zeros

namespace invariant_function_structure
namespace Core
namespace zero_factorization_log_deriv

open Complex Filter Topology Metric

theorem zero_counting_bound_zero_factorization_log_deriv_3 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0) (r M : ℝ)
    (hr : 0 < r) (hM : 1 ≤ M) (hb : ∀ z : ℂ, ‖z - s₀‖ = 2 * r → ‖F z‖ ≤ M) (T : Finset ℂ)
    (hT : ∀ ρ ∈ T, F ρ = 0 ∧ ‖ρ - s₀‖ ≤ r) :
    ∑ ρ ∈ T, (analyticOrderNatAt F ρ : ℝ) ≤ Real.log (M / ‖F s₀‖) / Real.log 2 := by
  have norm_inv_two_real_le_one : |2 * r| = 2 * r := abs_of_pos (by linarith)
  have hr1 : |r| = r := abs_of_pos hr
  have hA : AnalyticOnNhd ℂ F (closedBall s₀ |2 * r|) := fun z _ => hF.analyticAt z
  have hA' : AnalyticOnNhd ℂ F (closedBall s₀ r) := fun z _ => hF.analyticAt z
  have key := hA.sum_divisor_le (c := s₀) (r := r) (R := 2 * r) (M := M)
    (by rw [hr1]; exact hr) (by rw [hr1, norm_inv_two_real_le_one]; linarith) hM h₀
    (by
      intro z hz
      rw [norm_inv_two_real_le_one, mem_sphere_iff_norm] at hz
      exact hb z hz)
  rw [show 2 * r / r = 2 by field_simp, hr1] at key
  set D := MeromorphicOn.divisor F (closedBall s₀ r) with hD
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall s₀ r)
  have h_valuation_bound_11 : ∀ ρ ∈ T, D ρ = (analyticOrderNatAt F ρ : ℤ) := by
    intro ρ hρ
    have hmem : ρ ∈ closedBall s₀ r := by
      rw [mem_closedBall, dist_eq_norm]; exact (hT ρ hρ).2
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hA' hmem, ← analytic_order_nat_cast_eq F hF s₀ h₀ ρ]
    simp
  have hsub : T ⊆ hfin.toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset, Function.mem_support, h_valuation_bound_11 ρ hρ]
    have := analytic_order_nat_at_zero_positive F hF s₀ h₀ ρ (hT ρ hρ).1
    omega
  have hnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hA' u
  have hsum : ∑ ρ ∈ T, D ρ ≤ ∑ᶠ u, D u := by
    rw [finsum_eq_sum D hfin]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hnn u)
  have hcast : ∑ ρ ∈ T, (analyticOrderNatAt F ρ : ℝ) = ((∑ ρ ∈ T, D ρ : ℤ) : ℝ) := by
    rw [Finset.sum_congr rfl h_valuation_bound_11]
    push_cast
    rfl
  rw [hcast]
  calc ((∑ ρ ∈ T, D ρ : ℤ) : ℝ) ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by exact_mod_cast hsum
    _ ≤ _ := key

end zero_factorization_log_deriv
end Core
end invariant_function_structure
