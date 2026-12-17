module

public import Proofs.adelic_height_formula

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

namespace transcendence_basis_data_gaussian_theta_transformations

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

private theorem is_fraction_ring_of_le {A B : Subalgebra L K} [IsFractionRing A K] (hAB : A ≤ B) :
    IsFractionRing B K := by
  refine IsFractionRing.of_field B K fun z ↦ ?_
  obtain ⟨x, y, -, hz⟩ := IsFractionRing.div_surjective (A := A) z
  exact ⟨Subalgebra.inclusion hAB x, Subalgebra.inclusion hAB y, hz.symm⟩

private def restrict_to_subalgebra (m : transcendence_basis_data_gaussian_theta_transformations L K g) (R : Subalgebra L K) (hR : R.FG)
    (hle : m.ring ≤ R) : transcendence_basis_data_gaussian_theta_transformations L K g :=
  haveI := m.isFractionRing
  { ring := R
    fg_property := hR
    isFractionRing := is_fraction_ring_of_le hle
    coord := fun j ↦ Subalgebra.inclusion hle (m.coord j)
    isTranscendenceBasis := m.isTranscendenceBasis
    coeff := Subalgebra.inclusion hle m.coeff
    coeff_ne_zero := by
      intro h
      apply m.coeff_ne_zero
      exact Subalgebra.inclusion_injective hle (by simpa using h) }

end transcendence_basis_data_gaussian_theta_transformations

open transcendence_basis_data_gaussian_theta_transformations in
theorem common_ring_existence_holds : common_ring_existence := by
  intro g L K _ _ _ m m'
  have hfg : (m.ring ⊔ m'.ring).FG := Subalgebra.FG.sup m.fg_property m'.fg_property
  refine ⟨m.restrict_to_subalgebra _ hfg le_sup_left, m'.restrict_to_subalgebra _ hfg le_sup_right, le_sup_left,
    fun _ ↦ rfl, rfl, le_sup_right, fun _ ↦ rfl, rfl, rfl⟩

end bounded_height_framework_2.gaussian_theta_transformations
