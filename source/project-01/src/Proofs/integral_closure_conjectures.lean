module
public import Proofs.smooth_adelic_approximation

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.integrally_closed_subalgebra_conjectures

open NumberField Module

def fraction_ring_localization_condition {K : Type} [Field K] (B O : Set K) : Prop :=
  ∀ y ∈ O, ∃ b ∈ B, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ O ∧ y = b * s⁻¹

def kaehler_differential_finite_generation_conjecture : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (B : Subalgebra (𝓞 L) K), finrank K Ω[K⁄L] = g → smooth_local_algebra L B →
    ∃ t : Fin g → K, (∀ i, t i ∈ B) ∧ ∀ b ∈ B, ∃ c : Fin g → K, (∀ i, c i ∈ B) ∧
      KaehlerDifferential.D L K b = ∑ i, c i • KaehlerDifferential.D L K (t i)

def ess_finite_type_and_formally_smooth_conjecture : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (B O : Subalgebra (𝓞 L) K), smooth_local_algebra L B → B ≤ O → fraction_ring_localization_condition (B : Set K) O →
    Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def integrally_closed_instances : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (B : Subalgebra (𝓞 L) K), smooth_local_algebra L B → IsNoetherianRing B ∧ IsIntegrallyClosed B

def local_avoidance_conjecture_integrally_closed_subalgebra_conjectures_2 : Prop := ∀ (K : Type) [Field K] (B : Subring K), IsNoetherianRing B →
  IsIntegrallyClosed B → IsFractionRing B K → ∀ x ∉ B, ∃ O : Subring K, B ≤ O ∧ (∀ y : K, y ∈ O ∨ y⁻¹ ∈ O) ∧
    fraction_ring_localization_condition (B : Set K) O ∧ x ∉ O

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.integrally_closed_subalgebra_conjectures
