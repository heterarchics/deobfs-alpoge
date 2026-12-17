import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.zeta_zero_sum_growth_bound

namespace invariant_function_structure
namespace Core
namespace zero_factorization_log_deriv

open Complex Filter Topology Metric

theorem analytic_order_ne_top (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0)
    (z : ℂ) : analyticOrderAt F z ≠ ⊤ := by
  have hA : AnalyticOnNhd ℂ F Set.univ := fun w _ => hF.analyticAt w
  have h0 : analyticOrderAt F s₀ ≠ ⊤ := by
    rw [(hF.analyticAt s₀).analyticOrderAt_eq_zero.2 h₀]
    exact ENat.zero_ne_top
  exact hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ s₀)
    (Set.mem_univ z) h0

theorem analytic_order_nat_cast_eq (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0)
    (z : ℂ) : ((analyticOrderNatAt F z : ℕ) : ℕ∞) = analyticOrderAt F z := by
  exact Nat.cast_analyticOrderNatAt (analytic_order_ne_top F hF s₀ h₀ z)

theorem analytic_order_nat_at_zero_positive (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0)
    (ρ : ℂ) (hρ : F ρ = 0) : 0 < analyticOrderNatAt F ρ := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have h1 := analytic_order_nat_cast_eq F hF s₀ h₀ ρ
  rw [h, Nat.cast_zero] at h1
  exact ((hF.analyticAt ρ).analyticOrderAt_eq_zero.1 h1.symm) hρ

theorem zeros_in_closed_ball_finite (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0)
    (c : ℂ) (r : ℝ) : {ρ : ℂ | F ρ = 0 ∧ ‖ρ - c‖ ≤ r}.Finite := by
  have hA : AnalyticOnNhd ℂ F Set.univ := fun w _ => hF.analyticAt w
  have hc := hA.preimage_zero_mem_codiscrete (x := s₀) h₀
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : IsClosed (F ⁻¹' {0}) := by
    simpa using (mem_codiscrete'.mp hc).1
  have hdi : IsDiscrete (F ⁻¹' {0}) := by
    simpa using (mem_codiscrete'.mp hc).2
  have hfin : (closedBall c r ∩ F ⁻¹' {0}).Finite :=
    ((isCompact_closedBall c r).inter_right nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation).finite (hdi.mono Set.inter_subset_right)
  refine hfin.subset ?_
  intro ρ hρ
  exact ⟨by simpa [mem_closedBall, dist_eq_norm] using hρ.2, by simpa using hρ.1⟩

theorem zeros_of_nonvanishing_holomorphic_are_countable (F : ℂ → ℂ) (hF : Differentiable ℂ F) (s₀ : ℂ) (h₀ : F s₀ ≠ 0) :
    {ρ : ℂ | F ρ = 0}.Countable := by
  have : {ρ : ℂ | F ρ = 0} ⊆ ⋃ n : ℕ, {ρ : ℂ | F ρ = 0 ∧ ‖ρ - 0‖ ≤ (n : ℝ)} := by
    intro ρ hρ
    exact Set.mem_iUnion.2 ⟨⌈‖ρ‖⌉₊, hρ, by simpa using Nat.le_ceil ‖ρ‖⟩
  exact (Set.countable_iUnion fun n : ℕ =>
    (zeros_in_closed_ball_finite F hF s₀ h₀ 0 (n : ℝ)).countable).mono this

end zero_factorization_log_deriv
end Core
end invariant_function_structure
