module
public import Proofs.integral_closure_conjectures

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.integrally_closed_subalgebra_conjectures

open NumberField

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def units_of_subalgebra_pair (B O : Subalgebra (𝓞 L) K) : Submonoid B where
  carrier := {s | (s : K) ≠ 0 ∧ (s : K)⁻¹ ∈ O}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by simpa using mul_ne_zero ha hb, ?_⟩
    simpa [mul_inv] using O.mul_mem hb' ha'
  one_mem' := ⟨by simp, by simpa using O.one_mem⟩

public theorem essentially_finite_type_and_formally_smooth : ess_finite_type_and_formally_smooth_conjecture := by
  intro L K _ _ _ _ B O hB h_subset_11 hfr
  obtain ⟨-, -, hft, eval_homogeneous_scaling_integral_nullstellensatz⟩ := hB
  letI : Algebra B O := (Subalgebra.inclusion h_subset_11).toRingHom.toAlgebra
  haveI : IsScalarTower (𝓞 L) B O := IsScalarTower.of_algebraMap_eq fun r => rfl
  haveI : IsLocalization (units_of_subalgebra_pair B O) O := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs0, h_remainder_12⟩
      exact isUnit_iff_exists_inv.mpr ⟨⟨_, h_remainder_12⟩, Subtype.ext (show (s : K) * (s : K)⁻¹ = 1 from
        mul_inv_cancel₀ hs0)⟩
    · rintro ⟨z, hz⟩
      obtain ⟨b, hb, s, hs, hs0, h_remainder_12, rfl⟩ := hfr z hz
      exact ⟨(⟨b, hb⟩, ⟨⟨s, hs⟩, hs0, h_remainder_12⟩), Subtype.ext (show b * s⁻¹ * s = b by
        rw [mul_assoc, inv_mul_cancel₀ hs0, mul_one])⟩
    · intro x y h
      exact ⟨1, by rw [Subalgebra.inclusion_injective h_subset_11 h]⟩
  have h1 : Algebra.EssFiniteType B O := Algebra.EssFiniteType.of_isLocalization (S := O) (units_of_subalgebra_pair B O)
  have h2 : Algebra.FormallySmooth B O := Algebra.FormallySmooth.of_isLocalization (Rₘ := O) (units_of_subalgebra_pair B O)
  exact ⟨Algebra.EssFiniteType.comp (R := 𝓞 L) (S := B) (T := O),
    Algebra.FormallySmooth.comp (R := 𝓞 L) (A := B) (B := O)⟩

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.integrally_closed_subalgebra_conjectures
