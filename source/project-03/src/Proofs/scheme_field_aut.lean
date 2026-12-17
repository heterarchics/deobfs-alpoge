import Proofs.schematization_data

namespace group_action_lifting.T

open CategoryTheory AlgebraicGeometry Matrix galois_stabilizer_arithmetic
variable {f f' : ℂ → ℂ → ℂ}
namespace scheme_automorphism_evaluation

theorem scheme_field_aut_ev {Y : Scheme.{0}} (σ : ℂ →+* ℂ) (x : Spec (.of ℂ) ⟶ Y) (U : Y.Opens)
    (h' : ⊤ ≤ (kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec σ ≫ x) ⁻¹ᵁ U) :
    ⊤ ≤ x ⁻¹ᵁ U ∧ ∀ s, kz_exponential_property.ev (kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec σ ≫ x) U s = σ (kz_exponential_property.ev x U s) := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := fun y _ => by
    have := h' (Set.mem_univ y)
    have e : kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec σ y = y := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    change x (kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec σ y) ∈ U at this
    rwa [e] at this
  refine ⟨h, fun s => ?_⟩
  rw [kz_exponential_property.ev, kz_exponential_property.ev, dif_pos h', dif_pos h,
    ← Scheme.Hom.appLE_comp_appLE (kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec σ) x _ ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (x.appLE _ ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ))

end scheme_automorphism_evaluation

end group_action_lifting.T
