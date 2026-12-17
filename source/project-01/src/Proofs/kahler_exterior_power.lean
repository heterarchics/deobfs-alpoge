module
public import Proofs.kahler_wedge_period_integral

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

variable {g : ℕ}

section Transport

variable (L K L' K' : Type) [Field L] [Field K] [Field L'] [Field K'] [Algebra L K]
  [Algebra L L'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def k_hler_differential_exterior_map : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  AlternatingMap.compLinearMap
    { (exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K with
      map_eq_zero_of_eq' := fun v _ _ h hij =>
        (exteriorPower.ιMulti K' g).map_eq_zero_of_eq v h hij }
    (KaehlerDifferential.map L L' K K')

private def k_hler_differential_exterior_linear : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (k_hler_differential_exterior_map L K L' K')

private lemma k_hler_differential_exterior_Multi (v : Fin g → Ω[K⁄L]) :
    k_hler_differential_exterior_linear L K L' K' (exteriorPower.ιMulti K g v) =
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.map L L' K K' (v i)) := by
  simp only [k_hler_differential_exterior_linear, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private lemma k_hler_differential_exterior_smul (k : K) (x : ⋀[K]^g Ω[K⁄L]) :
    k_hler_differential_exterior_linear L K L' K' (k • x) = algebraMap K K' k • k_hler_differential_exterior_linear L K L' K' x := by
  rw [map_smul, algebraMap_smul]

private lemma commutes_with_algebra_map_gaussian_theta_transformations (f : Fin (g + 1) → K) :
    k_hler_differential_exterior_linear L K L' K' (kaehler_differential_wedge_sum L f) =
      kaehler_differential_wedge_sum L' (fun j => algebraMap K K' (f j)) := by
  simp only [kaehler_differential_wedge_sum, map_sum, k_hler_differential_exterior_smul, k_hler_differential_exterior_Multi, KaehlerDifferential.map_D,
    map_mul, map_pow, map_neg, map_one]

private lemma preserves_gaussian_theta_transformations [NumberField L] (m : transcendence_basis_data_gaussian_theta_transformations L K g) :
    k_hler_differential_exterior_linear L K L' K' (m.canonical_kahler_generator L K) = m.canonical_kahler_generator L' K' := by
  rw [transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, k_hler_differential_exterior_smul, k_hler_differential_exterior_Multi]
  simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]

end Transport

theorem period_base_change_compatibility_holds : period_base_change_compatibility := by
  intro g L K _ _ _ _ m L' _ _ _ K' _ _ _ _ _ _ f e h
  rw [← commutes_with_algebra_map_gaussian_theta_transformations L K L' K', h, k_hler_differential_exterior_smul, preserves_gaussian_theta_transformations]

end bounded_height_framework_2.gaussian_theta_transformations
