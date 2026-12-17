module
public import Proofs.finite_measure_entropy

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.maximizing_element_existence
open Finset
open scoped Classical

variable {Ω₁ Ω₂ alg_closed_field : Type}

theorem exists_maximizing_element_in_B (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset alg_closed_field) (hB : B.Nonempty)
    (E : Ω₁ → Ω₂ → alg_closed_field → Prop) : ∃ b₀ ∈ B, (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).measure_of_event (fun ω => E ω.1 ω.2.1 ω.2.2) ≤
      (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).measure_of_event (fun ω => E ω.1 b₀ ω.2.2) := by
  set g : Ω₂ → ℝ := fun b => ∑ a ∈ A, ∑ c ∈ C, if E a b c then (1 : ℝ) else 0 with hg
  obtain ⟨b₀, hb₀, hmax⟩ := B.exists_max_image g hB
  refine ⟨b₀, hb₀, ?_⟩
  have key : ∀ F : Ω₁ → Ω₂ → alg_closed_field → Prop, (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).measure_of_event (fun ω => F ω.1 ω.2.1 ω.2.2) =
      (∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, if F a b c then (1 : ℝ) else 0) * (1 / #(A ×ˢ B ×ˢ C)) := by
    intro F
    simp only [finitely_supported_weighted_measure.measure_of_event, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, sum_filter, sum_product]
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  rw [key E, key fun a _ c => E a b₀ c]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc ∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, (if E a b c then (1 : ℝ) else 0) = ∑ b ∈ B, g b := rfl
    _ ≤ ∑ b ∈ B, g b₀ := sum_le_sum fun b hb => hmax b hb
    _ = ∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, (if E a b₀ c then (1 : ℝ) else 0) := rfl

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.maximizing_element_existence
