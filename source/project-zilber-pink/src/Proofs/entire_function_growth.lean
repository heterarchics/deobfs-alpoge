import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.zeta_zero_sum_growth_bound

namespace invariant_function_structure
namespace Core
namespace cauchy_kernel_integral_bounds

open Complex Filter Topology Metric

private lemma entire_function_growth_bound (f : ℂ → ℂ) (h : growth_bound_exp_one_half_power f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, ‖f s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 1, le_max_right _ _, fun s => ?_⟩
  have x0 : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have hM : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  calc ‖f s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) := hC s
    _ ≤ max C 1 * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 1 * Real.exp (max C 1 * ‖s‖ ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) x0)) hM

theorem finite_product_preserves_growth {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    (hG : ∀ j ∈ S, growth_bound_exp_one_half_power (F j)) : growth_bound_exp_one_half_power (fun s => ∏ j ∈ S, F j s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, fun s => ?_⟩
    simp only [Finset.prod_empty, norm_one, one_mul]
    exact Real.one_le_exp (Real.rpow_nonneg (norm_nonneg _) _)
  | insert j S hj ih =>
    have wronskian_valuation_bounds := ih (fun i hi => hG i (Finset.mem_insert_of_mem hi))
    obtain ⟨C₁, hC₁, h₁⟩ := entire_function_growth_bound _ wronskian_valuation_bounds
    obtain ⟨C₂, hC₂, h₂⟩ := entire_function_growth_bound _ (hG j (Finset.mem_insert_self j S))
    refine ⟨C₁ * C₂ + C₁ + C₂, fun s => ?_⟩
    have x0 : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have h₁s := h₁ s
    simp only at h₁s ⊢
    rw [Finset.prod_insert hj, norm_mul]
    calc ‖F j s‖ * ‖∏ i ∈ S, F i s‖
        ≤ (C₂ * Real.exp (C₂ * ‖s‖ ^ (3 / 2 : ℝ))) * (C₁ * Real.exp (C₁ * ‖s‖ ^ (3 / 2 : ℝ))) :=
          mul_le_mul (h₂ s) h₁s (norm_nonneg _) (by positivity)
      _ = (C₁ * C₂) * Real.exp ((C₁ + C₂) * ‖s‖ ^ (3 / 2 : ℝ)) := by
          rw [add_mul, Real.exp_add]; ring
      _ ≤ (C₁ * C₂ + C₁ + C₂) * Real.exp ((C₁ * C₂ + C₁ + C₂) * ‖s‖ ^ (3 / 2 : ℝ)) :=
          mul_le_mul (by nlinarith)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by nlinarith) x0))
            (Real.exp_pos _).le (by nlinarith)

end cauchy_kernel_integral_bounds
end Core
end invariant_function_structure
