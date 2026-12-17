module
public import Proofs.finite_measure_entropy

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.product_measure_slices
open Finset
open scoped Classical

variable {Ω₁ Ω₂ : Type}

theorem product_measure_marginal_product_measure_slices (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (E : Ω₁ × Ω₂ → Prop) :
    (μ₁.finset_prod_x μ₂).measure_of_event E = ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * μ₁.measure_of_event fun ω₁ => E (ω₁, ω₂) := by
  unfold finitely_supported_weighted_measure.measure_of_event finitely_supported_weighted_measure.finset_prod_x
  simp only
  rw [sum_filter, sum_product_right]
  refine sum_congr rfl fun ω₂ _ => ?_
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun ω₁ _ => ?_
  split_ifs <;> ring

theorem exists_slice_lower_bound_product_measure (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (h₂ : μ₂.is_probability_measure_entropy_mutual_information_fundamentals) (E : Ω₁ × Ω₂ → Prop) {κ : ℝ}
    (h : κ ≤ (μ₁.finset_prod_x μ₂).measure_of_event E) : ∃ ω₂ ∈ μ₂.supp, κ ≤ μ₁.measure_of_event fun ω₁ => E (ω₁, ω₂) := by
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  rw [product_measure_marginal_product_measure_slices] at h
  have hsum : ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * ((μ₁.measure_of_event fun ω₁ => E (ω₁, ω₂)) - κ) = 0 := by
    refine le_antisymm ?_ ?_
    · exact sum_nonpos fun ω₂ hω₂ => mul_nonpos_of_nonneg_of_nonpos (h₂.1 ω₂) (by linarith [kernel_nonzero ω₂ hω₂])
    · have : ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * ((μ₁.measure_of_event fun ω₁ => E (ω₁, ω₂)) - κ) =
          (∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * μ₁.measure_of_event fun ω₁ => E (ω₁, ω₂)) - κ * ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [this, h₂.2]
      linarith
  have house_zero_eq_zero_house_function_and_theta_polynomials := (sum_eq_zero_iff_of_nonpos fun ω₂ hω₂ =>
    mul_nonpos_of_nonneg_of_nonpos (h₂.1 ω₂) (by linarith [kernel_nonzero ω₂ hω₂])).1 hsum
  have hw : ∀ ω₂ ∈ μ₂.supp, μ₂.w ω₂ = 0 := fun ω₂ hω₂ => by
    rcases mul_eq_zero.1 (house_zero_eq_zero_house_function_and_theta_polynomials ω₂ hω₂) with h0 | h0
    · exact h0
    · linarith [kernel_nonzero ω₂ hω₂]
  have := h₂.2
  rw [sum_eq_zero hw] at this
  norm_num at this

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.product_measure_slices
