module
public import Proofs.dual_valuation_props

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
open KaehlerDifferential

namespace dual_wronskian_transfer_dual_space_heights_3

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

private lemma dual_map_commutes_with_algebra_map (φ : K) (x : Fin g → K) :
    k_hler_differential_exterior_linear g L K L' K' (eval_2 L φ x) = eval_2 L' (algebraMap K K' φ) (algebraMap K K' ∘ x) :=
  kaehler_exterior_power_on_de_rham φ x

theorem dual_sum_preserved_under_algebra_map {n : ℕ} (φ : Fin n → K) (x : Fin n → Fin g → K) (h : ∑ j, eval_2 L (φ j) (x j) = 0) :
    ∑ j, eval_2 L' (algebraMap K K' (φ j)) (algebraMap K K' ∘ x j) = 0 := by
  have := congrArg (k_hler_differential_exterior_linear g L K L' K') h
  simpa [map_sum, dual_map_commutes_with_algebra_map] using this

end dual_wronskian_transfer_dual_space_heights_3

public theorem dual_wronskian_transfer_dual_space_heights_2 : dual_prop_implication_a := by
  intro hB L F L' F' _ _ _ _ _ _ _ a ψ g n φ x hψ
  letI : Algebra L L' := a.toAlgebra
  letI : Algebra F F' := ψ.toAlgebra
  letI : Algebra L F' := ((algebraMap L' F').comp a).toAlgebra
  haveI : IsScalarTower L L' F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L F F' := IsScalarTower.of_algebraMap_eq fun r => (RingHom.congr_fun hψ r).symm
  have fwd : ∀ {n : ℕ} (φ : Fin n → F) (x : Fin n → Fin g → F), ∑ j, eval_2 L (φ j) (x j) = 0 →
      ∑ j, eval_2 L' (ψ (φ j)) (ψ ∘ x j) = 0 := fun φ x h => dual_wronskian_transfer_dual_space_heights_3.dual_sum_preserved_under_algebra_map (L := L) (L' := L') φ x h
  refine ⟨fwd φ x, fun _ ⟨T, hT⟩ h => ?_⟩
  obtain ⟨c, hc, -⟩ := ((hB L F g T).2.2 hT).1 (∑ j, eval_2 L (φ j) (x j))
  have h2 : ∑ j : Fin (n + 1), eval_2 L ((Fin.cons (-c) φ : Fin (n + 1) → F) j)
      ((Fin.cons T x : Fin (n + 1) → Fin g → F) j) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hc]
    simp only [eval_2, neg_smul, neg_add_cancel]
  have h3 := fwd _ _ h2
  rw [Fin.sum_univ_succ] at h3
  simp only [Fin.cons_zero, Fin.cons_succ] at h3
  rw [h, add_zero] at h3
  haveI : CharZero L' := charZero_of_injective_algebraMap a.injective
  have hind : AlgebraicIndependent L' (ψ ∘ T) :=
    (hT.1.map' (f := IsScalarTower.toAlgHom L F F') ψ.injective).extendScalars L'
  have kernel_nonzero := ((hB L' F' g (ψ ∘ T)).2.1).mp hind
  have aeval_homogeneous_scaling_span_integrality_transcendence : eval_2 L' (ψ (-c)) (ψ ∘ T) = ψ (-c) • eval_2 L' 1 (ψ ∘ T) := by simp [eval_2, smul_smul]
  rw [aeval_homogeneous_scaling_span_integrality_transcendence] at h3
  have hc0 : c = 0 := by simpa using (smul_eq_zero.mp h3).resolve_right kernel_nonzero
  rw [hc, hc0]
  simp [eval_2]

end bounded_height_framework.gaussian_theta_transformations.Dual
