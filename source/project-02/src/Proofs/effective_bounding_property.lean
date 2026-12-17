module
public import Proofs.p_adic_height_bound
public import Proofs.fast_growing_dependence_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open MvPolynomial NumberField Module diophantine_approximation_height_bounds
open bounded_height_framework.height_bound_monomial_system (discr_log_bound_height_bound_monomial_system)
open bounded_height_framework.V.algebraic_independence_bounding (good_function_structure_probabilistic_independence_bounds bounded_height_number_field_structure)

def height_bound_auxiliary (G : ℕ → ℕ) : Prop :=
  good_function_structure_probabilistic_independence_bounds G ∧ ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι)
    (β : φ → ι) (s : ℕ), 0 < s → Fintype.card ι ≤ s → Fintype.card ζ ≤ s → Fintype.card φ ≤ s →
    (∀ q ∈ S, bounded_height_number_field_structure s q) → p_adic_independence_condition_linear_recurrence_and_polynomial_bounds (Ideal.span S) z β s →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), discr_log_bound_height_bound_monomial_system F ≤ J / G s →
        ideal_vanishes_at_linear_recurrence_and_polynomial_bounds (Ideal.span S) t → (∀ f i, ht (t (z f i)) ≤ s * J) → (∀ f, ht (t (β f)) ≤ s * J) →
        (∀ f, t (β f) ≠ 0) →
        (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (J / G s)) →
        logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => t (β f)) a b < J / s

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
