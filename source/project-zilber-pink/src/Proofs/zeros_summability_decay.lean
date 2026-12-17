import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.zeta_zero_sum_growth_bound
import Proofs.zero_counting_bound
import Proofs.polynomial_growth_summable
import Proofs.log_derivative_formula

namespace invariant_function_structure
namespace Core

open Complex

theorem summable_zeros_weighted (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : growth_bound_exp_one_half_power F) (s₀ : ℂ)
    (h₀ : F s₀ ≠ 0) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
  obtain ⟨K, hK⟩ := zero_factorization_log_deriv.zero_counting_bound_zero_factorization_log_deriv_2 F hF hG s₀ h₀
  refine zero_factorization_log_deriv.summable_from_polynomial_growth_bound (fun ρ : {ρ : ℂ // F ρ = 0} => (ρ : ℂ))
    (fun ρ => (analyticOrderNatAt F (ρ : ℂ) : ℝ)) (fun _ => Nat.cast_nonneg _) K ?_
  intro R hR T hT
  have h := hK R hR (T.map ⟨Subtype.val, Subtype.val_injective⟩) (by
    intro ρ hρ
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hρ
    obtain ⟨x, hx, rfl⟩ := hρ
    exact ⟨x.2, hT x hx⟩)
  simpa [Finset.sum_map] using h

theorem summable_zeros_with_decay (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : growth_bound_exp_one_half_power F) (s₀ : ℂ)
    (h₀ : F s₀ ≠ 0) (g : ℂ → ℂ) (K : ℝ)
    (hg : ∀ ρ : ℂ, F ρ = 0 → ‖g ρ‖ ≤ K * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ))) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℂ) * g ρ) := by
  have hs := summable_zeros_weighted F hF hG s₀ h₀
  refine Summable.of_norm_bounded (hs.mul_left K) (fun ρ => ?_)
  rw [norm_mul, Complex.norm_natCast]
  calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖g ρ‖
      ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (K * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hg ρ ρ.2) (Nat.cast_nonneg _)
    _ = K * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by ring

theorem log_derivative_difference_formula (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : growth_bound_exp_one_half_power F)
    (s s₀ : ℂ) (hs : F s ≠ 0) (hs₀ : F s₀ ≠ 0) :
    logDeriv F s - logDeriv F s₀ = sum_bound_bounded_arithmetic_instances_2 F (fun ρ => 1 / (s - ρ) - 1 / (s₀ - ρ)) := by
  exact zero_factorization_log_deriv.log_derivative_integral_formula F hF hG s s₀ hs hs₀

end Core
end invariant_function_structure
