import Proofs.schematization_data

namespace group_action_lifting.T

open CategoryTheory AlgebraicGeometry Matrix galois_stabilizer_arithmetic
variable {f f' : ℂ → ℂ → ℂ}
namespace scheme_automorphism_evaluation

theorem eval_comp_ring_hom {Y : Scheme.{0}} (σ : ℂ →+* ℂ) (x : Spec (.of ℂ) ⟶ Y) (U : Y.Opens)
    (h' : ⊤ ≤ (axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification σ ≫ x) ⁻¹ᵁ U) :
    ⊤ ≤ x ⁻¹ᵁ U ∧ ∀ s, axiom_bundle.ev (axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification σ ≫ x) U s = σ (axiom_bundle.ev x U s) := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := fun y _ => by
    have := h' (Set.mem_univ y)
    have e : axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification σ y = y := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    change x (axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification σ y) ∈ U at this
    rwa [e] at this
  refine ⟨h, fun s => ?_⟩
  rw [axiom_bundle.ev, axiom_bundle.ev, dif_pos h', dif_pos h,
    ← Scheme.Hom.appLE_comp_appLE (axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification σ) x _ ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (x.appLE _ ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ))

end scheme_automorphism_evaluation

end group_action_lifting.T
