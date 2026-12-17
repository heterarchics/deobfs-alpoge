import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.zeta_zero_sum_growth_bound
import Proofs.analytic_order_zeros

namespace invariant_function_structure
namespace Core
namespace cauchy_kernel_integral_bounds

open Complex Filter Topology Metric

private lemma analytic_order_product_sum {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ j ∈ S, Differentiable ℂ (F j)) (s₀ : ℂ) (h₀ : ∀ j ∈ S, F j s₀ ≠ 0) (z : ℂ) :
    analyticOrderNatAt (fun s => ∏ j ∈ S, F j s) z = ∑ j ∈ S, analyticOrderNatAt (F j) z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h1 : analyticOrderAt (fun _ : ℂ => (1 : ℂ)) z = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr one_ne_zero)
    simp [analyticOrderNatAt, h1]
  | insert a S ha ih =>
    have hFa : Differentiable ℂ (F a) := hF a (Finset.mem_insert_self a S)
    have formally_smooth_2 : ∀ j ∈ S, Differentiable ℂ (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have h_fa_ne_zero : F a s₀ ≠ 0 := h₀ a (Finset.mem_insert_self a S)
    have h_nonzero_on_s : ∀ j ∈ S, F j s₀ ≠ 0 := fun j hj => h₀ j (Finset.mem_insert_of_mem hj)
    have h_divides_2 : Differentiable ℂ (fun s => ∏ j ∈ S, F j s) := by
      intro s
      exact DifferentiableAt.fun_finsetProd (fun j hj => formally_smooth_2 j hj s)
    have hP0 : (fun s => ∏ j ∈ S, F j s) s₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr h_nonzero_on_s
    have h_sum_elim_eq : (fun s => ∏ j ∈ insert a S, F j s) = F a * (fun s => ∏ j ∈ S, F j s) := by
      funext s
      simp [Finset.prod_insert ha]
    rw [h_sum_elim_eq, analyticOrderNatAt_mul (hFa.analyticAt z) (h_divides_2.analyticAt z)
      (invariant_function_structure.Core.zero_factorization_log_deriv.analytic_order_ne_top (F a) hFa s₀ h_fa_ne_zero z)
      (invariant_function_structure.Core.zero_factorization_log_deriv.analytic_order_ne_top _ h_divides_2 s₀ hP0 z), ih formally_smooth_2 h_nonzero_on_s, Finset.sum_insert ha]

private lemma support_analytic_order_weighted (F : ℂ → ℂ) (g : ℂ → ℝ) :
    Function.support (fun ρ : ℂ => (analyticOrderNatAt F ρ : ℝ) * g ρ) ⊆ {ρ | F ρ = 0} := by
  intro ρ hρ
  by_contra h
  apply hρ
  have h0 : analyticOrderAt F ρ = 0 := analyticOrderAt_eq_zero.mpr (Or.inr h)
  simp [analyticOrderNatAt, h0]

theorem integral_analytic_order_product_sum {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ j ∈ S, Differentiable ℂ (F j)) (s₀ : ℂ) (h₀ : ∀ j ∈ S, F j s₀ ≠ 0) (g : ℂ → ℝ)
    (hg : ∀ j ∈ S, Summable (fun ρ : {ρ : ℂ // F j ρ = 0} =>
      (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) * g ρ)) :
    sum_analytic_order_times_real_function (fun s => ∏ j ∈ S, F j s) g = ∑ j ∈ S, sum_analytic_order_times_real_function (F j) g := by
  classical
  have hsum : ∀ j ∈ S, Summable (fun ρ : ℂ => (analyticOrderNatAt (F j) ρ : ℝ) * g ρ) := by
    intro j hj
    have h1 := (summable_subtype_iff_indicator (s := {ρ | F j ρ = 0})
      (f := fun ρ : ℂ => (analyticOrderNatAt (F j) ρ : ℝ) * g ρ)).mp (by exact hg j hj)
    rwa [Set.indicator_eq_self.mpr (support_analytic_order_weighted (F j) g)] at h1
  have main_theorem_conjugation_vanishing : ∀ j ∈ S, sum_analytic_order_times_real_function (F j) g = ∑' ρ : ℂ, (analyticOrderNatAt (F j) ρ : ℝ) * g ρ := by
    intro j _
    unfold sum_analytic_order_times_real_function
    exact tsum_subtype_eq_of_support_subset (s := {ρ | F j ρ = 0})
      (support_analytic_order_weighted (F j) g)
  have hP : sum_analytic_order_times_real_function (fun s => ∏ j ∈ S, F j s) g = ∑' ρ : ℂ,
      (analyticOrderNatAt (fun s => ∏ j ∈ S, F j s) ρ : ℝ) * g ρ := by
    unfold sum_analytic_order_times_real_function
    exact tsum_subtype_eq_of_support_subset (s := {ρ | (fun s => ∏ j ∈ S, F j s) ρ = 0})
      (support_analytic_order_weighted _ g)
  rw [hP]
  have jacobian_eq : (fun ρ : ℂ => (analyticOrderNatAt (fun s => ∏ j ∈ S, F j s) ρ : ℝ) * g ρ) =
      fun ρ => ∑ j ∈ S, (analyticOrderNatAt (F j) ρ : ℝ) * g ρ := by
    funext ρ
    rw [analytic_order_product_sum S F hF s₀ h₀ ρ, Nat.cast_sum, Finset.sum_mul]
  rw [jacobian_eq, Summable.tsum_finsetSum hsum]
  exact Finset.sum_congr rfl (fun j hj => (main_theorem_conjugation_vanishing j hj).symm)

end cauchy_kernel_integral_bounds
end Core
end invariant_function_structure
