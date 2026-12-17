import Proofs.valuation_trace_galois
import Proofs.galois_valuation_kahler_2

open Module

namespace bounded_height_framework_2.schneider_transcendence_height.galois_valuation_kahler

variable {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E]

theorem valuation_of_mem_set (O : ValuationSubring E) (hk : ∀ a : k, algebraMap k E a ∈ O) (n : ℕ) :
    ∀ (K : Type) [Field K] [Algebra K E] [FiniteDimensional K E] [IsGalois K E], finrank K E = n →
      (∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O) →
        ∀ y : E, log_derivatives k y ∈ kahler_span k O (Set.range (algebraMap K E)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K _ _ _ _ hn hσ y
  by_cases hfix : ∀ (τ : E ≃ₐ[K] E) β, τ β = β
  · obtain ⟨a, rfl⟩ : y ∈ Set.range (algebraMap K E) :=
      IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed y).mpr fun τ => hfix τ y)
    exact Submodule.subset_span ⟨_, ⟨a, rfl⟩, rfl⟩
  push Not at hfix
  obtain ⟨τ, β, hτ⟩ := hfix
  obtain ⟨γ, hγ, ⟨σ₀, h_convolution⟩, hsep⟩ := valuation_nonfixed_element (k := k) O hk hσ hτ
  have hbot : IntermediateField.adjoin K {γ} ≠ ⊥ := by
    rw [Ne, IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot]
    rintro ⟨a, rfl⟩
    exact h_convolution (σ₀.commutes a)
  have hlt : finrank (IntermediateField.adjoin K {γ}) E < n := by
    have h1 : finrank K (IntermediateField.adjoin K {γ}) ≠ 1 :=
      fun h => hbot (IntermediateField.finrank_eq_one_iff.mp h)
    have h0 : 0 < finrank K (IntermediateField.adjoin K {γ}) := Module.finrank_pos
    have h2 : 0 < finrank (IntermediateField.adjoin K {γ}) E := Module.finrank_pos
    rw [← hn, ← Module.finrank_mul_finrank K (IntermediateField.adjoin K {γ}) E]
    nlinarith [Nat.lt_of_le_of_ne h0 (Ne.symm h1)]
  have hσ' : ∀ (σ : E ≃ₐ[IntermediateField.adjoin K {γ}] E) x, σ x ∈ O ↔ x ∈ O :=
    fun σ x => hσ (σ.restrictScalars K) x
  refine Submodule.span_le.mpr ?_ (ih _ hlt (IntermediateField.adjoin K {γ}) rfl hσ' y)
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  exact galois_adjoin_element_valuation_in_range O hσ hγ hsep z.2

end bounded_height_framework_2.schneider_transcendence_height.galois_valuation_kahler

namespace bounded_height_framework_2.schneider_transcendence_height

theorem galois_preserving_kahler_consequence : galois_preserving_kahler := by
  intro k K E _ _ _ _ _ _ _ _ _ _ O hk hσ y
  exact galois_valuation_kahler.valuation_of_mem_set O hk _ K rfl hσ y

end bounded_height_framework_2.schneider_transcendence_height
