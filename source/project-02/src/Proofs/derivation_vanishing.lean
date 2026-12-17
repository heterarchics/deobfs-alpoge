module
public import Proofs.germ_properties

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem

namespace derivation_vanishing_on_rationals

variable {K : Type} [Field K] [CharZero K]

theorem derivation_vanishes_on_bottom_intermediate_field (d : Derivation ℚ K K) {x : K}
    (hx : x ∈ (⊥ : IntermediateField ℚ K)) : d x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact d.map_algebraMap q

theorem derivation_sum_linearity {ι : Type} (s : Finset ι) (g : ι → K) (D : ι → Derivation ℚ K K)
    (x : K) : (∑ i ∈ s, g i • D i) x = ∑ i ∈ s, g i * D i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

end derivation_vanishing_on_rationals

open derivation_vanishing_on_rationals in
theorem another_implication_step_holds : derivation_vanishing_on_rationals := by
  intro h_intro_38 F _ 𝒢 d
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ 𝒢.K) 𝒢.T :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ 𝒢.K)).mp 𝒢.basis
  refine sub_eq_zero.1 (h_intro_38 𝒢.K ⊥ 𝒢.K (Fin 𝒢.s) 𝒢.T hbot _ (fun x hx => ?_) (fun j => ?_))
  · rw [Derivation.sub_apply, derivation_sum_linearity, derivation_vanishes_on_bottom_intermediate_field d hx]
    simp [derivation_vanishes_on_bottom_intermediate_field _ hx]
  · rw [Derivation.sub_apply, derivation_sum_linearity]
    simp [𝒢.dual]

end bounded_height_framework.V.height_bound_roth_theorem
