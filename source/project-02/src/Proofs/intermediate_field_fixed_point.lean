import Proofs.flat_derivation_extension
import Proofs.transcendence_ess_finite_type
import Proofs.transcendence_basis_lift

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

theorem intermediate_field_finite_generation_fixed_point : prop_alias_intermediate_field_finite_generation := by
  intro K Ω _ _ _ _ M E
  refine ⟨fun h_one_le_max hE => ?_, fun _ x hx => ?_⟩
  · let : Algebra M E := (IntermediateField.inclusion h_one_le_max).toRingHom.toAlgebra
    have : IsScalarTower K M E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.EssFiniteType K E := IntermediateField.essFiniteType_iff.mpr hE
    have := transcendence_basis_galois_fixed.essFiniteType_of_scalar_tower K M E
    exact IntermediateField.essFiniteType_iff.mp this
  · have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    obtain ⟨c, hc⟩ := transcendence_basis_galois_fixed.fixed_by_all_automorphisms_implies_base x hx
    rw [← hc]
    exact c.2

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
