module
public import Proofs.kahler_differential_nonvanishing

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain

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

end Transport

theorem main_theorem_gaussian_theta_transformations_12 : implies_gaussian_theta_transformations_2 (g := g) := by
  intro L K _ _ _ _ m hm
  obtain ⟨c, n, S, hc, hcover, h_deformation⟩ := hm
  refine ⟨c, hc, ?_⟩
  intro L' _ _ _ K' _ _ _ _ _ _ w' O hO
  obtain ⟨k, hk⟩ := hcover (O.comap (algebraMap K K')) fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply L K K',
      IsScalarTower.algebraMap_apply L L' K']
    apply hO
    rw [← RingOfIntegers.mapRingHom_apply]
    exact w'.valuation_le_one _
  obtain ⟨N, a, u, ha, hω⟩ := h_deformation k
  refine ⟨N, fun j => algebraMap K K' (a j),
    fun j i => Units.map (algebraMap K K' : K →* K') (u j i), fun j => ?_, ?_⟩
  · exact ValuationSubring.mem_comap.1 (hk (ha j))
  · have h1 : k_hler_differential_exterior_linear L K L' K' (m.canonical_kahler_generator L K) = m.canonical_kahler_generator L' K' := by
      rw [transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, k_hler_differential_exterior_smul, k_hler_differential_exterior_Multi]
      simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← h1, hω, k_hler_differential_exterior_smul, map_sum, ← IsScalarTower.algebraMap_apply L K K']
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [k_hler_differential_exterior_smul, k_hler_differential_exterior_Multi]
    congr 2
    funext i
    simp only [map_smul, KaehlerDifferential.map_D, Units.coe_map, MonoidHom.coe_coe]
    rw [← map_inv₀, algebraMap_smul]

end bounded_height_framework_2.gaussian_theta_transformations
