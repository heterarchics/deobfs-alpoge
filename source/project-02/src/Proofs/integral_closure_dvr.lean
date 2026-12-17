import Proofs.discrete_valuation_ring

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle

theorem integral_closure_preservation_under_surjection (c : pair_with_step_bound) (ge : geometric_structure_bundle) {O F κ : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field F] [PerfectField F] [Algebra O F] [IsFractionRing O F] [Field κ] [PerfectField κ]
    {g : ℕ} (τ : O →+* κ) (hτ : Function.Surjective τ) (C : step_function_structure_matrix_step_filtration_foundations O g) (hC : C.good_hypotheses)
    (hF : IsIntegrallyClosed (C.map (algebraMap O F)).ring) (hκ : IsIntegrallyClosed (C.map τ).ring) :
    C.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => 1 := by
  intro L _ _ ρ
  have key : ∀ (k : Type) [Field k] [PerfectField k] (σ : O →+* k) (ρ' : k →+* L), (∀ a, ρ' (σ a) = ρ a) →
      IsIntegrallyClosed (C.map σ).ring → IsIntegrallyClosed (C.map ρ).ring := fun k _ _ σ ρ' h hk => by
    obtain rfl : ρ'.comp σ = ρ := RingHom.ext h
    exact (ge k g _ ((c.height_with_iff.ring_span_char O g C hC).2.2.2.2.2.1 k σ).1 hk L ρ').1 ⟨(), by simp⟩
  refine iff_of_true ⟨(), by simp⟩ ?_
  by_cases h : RingHom.ker ρ = ⊥
  · have hi := (RingHom.injective_iff_ker_eq_bot ρ).2 h
    exact key F _ (IsFractionRing.lift hi) (IsFractionRing.lift_algebraMap hi) hF
  · have e : RingHom.ker τ ≤ RingHom.ker ρ := (IsLocalRing.ker_eq_maximalIdeal τ hτ).trans_le
      (IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime ρ).isMaximal h)).ge
    exact key κ τ (τ.liftOfSurjective hτ ⟨ρ, e⟩) (RingHom.liftOfRightInverse_comp_apply _ _ _ _) hκ

end bounded_height_framework.height_bound_conjectures_2.Field
