module
public import Proofs.adelic_height_formula

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

variable {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def kaehler_exterior_power_map (g : ℕ) :
    Ω[K⁄L] [⋀^Fin g]→ₗ[K] (⋀[K']^g Ω[K'⁄L']) where
  toMultilinearMap :=
    ((exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K).compLinearMap
      (fun _ => KaehlerDifferential.map L L' K K')
  map_eq_zero_of_eq' v i j boolean_component_weight hij := by
    exact (exteriorPower.ιMulti K' g).map_eq_zero_of_eq
      (fun k => KaehlerDifferential.map L L' K K' (v k)) (by simp only [boolean_component_weight]) hij

private def exterior_power_map_linear_equiv (g : ℕ) : (⋀[K]^g Ω[K⁄L]) →ₗ[K] (⋀[K']^g Ω[K'⁄L']) :=
  exteriorPower.alternatingMapLinearEquiv (kaehler_exterior_power_map (L := L) (L' := L') g)

private theorem exterior_power_map_compatibility [NumberField L] {g : ℕ} (m : transcendence_basis_data_gaussian_theta_transformations L K g) :
    exterior_power_map_linear_equiv (L := L) (L' := L') (K' := K') g m.eval_2 = m.canonical_kahler_generator L' K' := by
  rw [transcendence_basis_data_gaussian_theta_transformations.eval_2, transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, map_smul, exterior_power_map_linear_equiv,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, ← algebraMap_smul K']
  congr 1
  change (exteriorPower.ιMulti K' g) (fun j => KaehlerDifferential.map L L' K K'
    (KaehlerDifferential.D L K (m.coord j : K))) = _
  simp only [KaehlerDifferential.map_D]

theorem main_result_97 : equivalence_implies_finite_val_equality := by
  intro g L K _ _ _ _ m m' h L' K' _ _ _ _ _ _ _ _
  rw [← exterior_power_map_compatibility, ← exterior_power_map_compatibility, show m.eval_2 = m'.eval_2 from h]

end bounded_height_framework.gaussian_theta_transformations
