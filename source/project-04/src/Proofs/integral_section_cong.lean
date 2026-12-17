import Proofs.analytic_function_algebra

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} {n : ℕ} {U : structure_with_polynomial_data X n} {F G : X → ℝ≥0∞}

theorem integral_cong_on_eq_on (h : EqOn F G U.Ω) : U.top_val F = U.top_val G :=
  lintegral_congr fun _ => tsum_congr fun x => h x.2.1

theorem integral_cong_ae_eq_on {N : Set X} (hN : volume (U.p '' N) = 0) (h : EqOn F G (U.Ω \ N)) :
    U.top_val F = U.top_val G := by
  refine lintegral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ξ hξ
  exact tsum_congr fun x => h ⟨x.2.1, fun hx => hξ ⟨x, hx, x.2.2⟩⟩

theorem integral_partition_of_unity {S : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → X} (hS : MeasurableSet S)
    (hσ : ∀ ξ ∈ S, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ) (hF : ∀ x ∈ U.Ω, x ∉ σ '' S → F x = 0) :
    U.top_val F = ∫⁻ ξ in S, F (σ ξ) := by
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun ξ => ?_
  by_cases hξ : ξ ∈ S
  · rw [indicator_of_mem hξ, tsum_eq_single (⟨σ ξ, hσ ξ hξ⟩ : U.fiber_of_p ξ)]
    rintro ⟨x, hx, hp⟩ kernel_nonzero
    refine hF x hx ?_
    rintro ⟨ζ, hζ, rfl⟩
    obtain rfl : ζ = ξ := (hσ ζ hζ).2.symm.trans hp
    exact kernel_nonzero rfl
  · rw [indicator_of_notMem hξ]
    refine ENNReal.tsum_eq_zero.2 ?_
    rintro ⟨x, hx, hp⟩
    refine hF x hx ?_
    rintro ⟨ζ, hζ, rfl⟩
    obtain rfl : ζ = ξ := (hσ ζ hζ).2.symm.trans hp
    exact hξ hζ

theorem integral_section_le_integral {S : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → X} (hS : MeasurableSet S)
    (hσ : ∀ ξ ∈ S, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ) (F : X → ℝ≥0∞) : ∫⁻ ξ in S, F (σ ξ) ≤ U.top_val F := by
  rw [← lintegral_indicator hS]
  refine lintegral_mono fun ξ => ?_
  by_cases hξ : ξ ∈ S
  · rw [indicator_of_mem hξ]
    exact ENNReal.le_tsum (f := fun x : U.fiber_of_p ξ => F x) ⟨σ ξ, hσ ξ hξ⟩
  · simp [indicator_of_notMem hξ]

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
