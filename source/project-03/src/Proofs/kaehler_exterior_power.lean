module
public import Proofs.shifted_box_lattice_injectivity

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open KaehlerDifferential

variable {g : ℕ} {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private lemma smul_comm_class_Kaehler : SMulCommClass L' K K' :=
  ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩

attribute [local instance] smul_comm_class_Kaehler

variable (g L K L' K') in
private def kaehler_exterior_power_multilinear_map : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  { ((exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K).compLinearMap
      fun _ => (KaehlerDifferential.map L L' K K').restrictScalars K with
    map_eq_zero_of_eq' := fun v i j boolean_component_weight hij =>
      (exteriorPower.ιMulti K' g).map_eq_zero_of_eq
        (fun k => KaehlerDifferential.map L L' K K' (v k)) (by simp only [boolean_component_weight]) hij }

variable (g L K L' K') in
private def k_hler_differential_exterior_linear : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (kaehler_exterior_power_multilinear_map g L K L' K')

private lemma kaehler_exterior_power_on_de_rham (c : K) (x : Fin g → K) :
    k_hler_differential_exterior_linear g L K L' K' (c • exteriorPower.ιMulti K g fun j => D L K (x j)) =
      algebraMap K K' c • exteriorPower.ιMulti K' g fun j => D L' K' (algebraMap K K' (x j)) := by
  rw [LinearMap.map_smul, k_hler_differential_exterior_linear, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    algebraMap_smul]
  simp [kaehler_exterior_power_multilinear_map]

theorem scalar_proportionality_preserved_under_base_change : scalar_compat_under_base_change := by
  intro g L K _ _ _ _ m m₀ a L' K' _ _ _ _ _ _ _ _ h
  have h' := congrArg (k_hler_differential_exterior_linear g L K L' K') h
  simp only [transcendence_basis_data_gaussian_theta_transformations.eval_2, ← smul_assoc, smul_eq_mul] at h'
  rw [kaehler_exterior_power_on_de_rham, kaehler_exterior_power_on_de_rham, map_mul, mul_smul,
    ← IsScalarTower.algebraMap_apply] at h'
  exact h'

end bounded_height_framework.gaussian_theta_transformations
