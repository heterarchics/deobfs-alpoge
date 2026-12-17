module
public import Proofs.weierstrass_sigma_pairing
public import Proofs.commuting_matrix_scalar

@[expose] public section

namespace valuation_height_bounds_3

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem field_embedding_scalar_action (hF : weierstrass_p_surjectivity_and_fiber_structure) (hL₁ : period_pair_matches_invariants W₁ L₁)
    (hL₂ : period_pair_matches_invariants W₂ L₂) (he₁ : is_full_p_torsion_embedding W₁ p e₁)
    (he₂ : is_full_p_torsion_embedding W₂ p e₂) {ω : ℂ} (h_orthogonal_nilpotent_2 : ω ∈ cocycle_hom_subgroup L₁ L₁)
    {h_add_hom : W₁.toAffine.Point →+ W₁.toAffine.Point}
    (h_proj_equiv : ∀ z, h_add_hom (weierstrass_point_map W₁ L₁ z) = weierstrass_point_map W₁ L₁ (ω * z))
    (hN : ∀ c : ZMod p, torsion_embedding_matrix e₁ e₁ h_add_hom ≠ c • 1) {β₁ : ℂ} (hβ₁ : β₁ ∈ cocycle_hom_subgroup L₁ L₂)
    {Ψ₁ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (h_next_bound : ∀ z, Ψ₁ (weierstrass_point_map W₁ L₁ z) = weierstrass_point_map W₂ L₂ (β₁ * z))
    (hX : ∀ a b : ZMod p, torsion_embedding_matrix e₁ e₂ Ψ₁ ≠ a • 1 + b • torsion_embedding_matrix e₁ e₁ h_add_hom)
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hcong : ∀ a b, point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) (weight_extension_exists : τ ω = ω) (tau_fixes_beta1 : τ β₁ = β₁) :
    ∃ c : ZMod p, ∀ v, point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₁ (e₁ v) = e₁ (c • v) := by
  have projection_tau_invariant : ∀ z, h_add_hom (weierstrass_point_map W₁ L₁ z) = weierstrass_point_map W₁ L₁ (τ ω * z) := by
    simpa only [weight_extension_exists] using h_proj_equiv
  have h_quotient_map : ∀ z, Ψ₁ (weierstrass_point_map W₁ L₁ z) = weierstrass_point_map W₂ L₂ (τ β₁ * z) := by
    simpa only [tau_fixes_beta1] using h_next_bound
  have h_s_eq_2 := weil_pairing_compatibility_under_automorphism hF τ hτ₁ hτ₁ hL₁ hL₁ he₁ he₁ (fun _ _ h => h) h_orthogonal_nilpotent_2 h_proj_equiv projection_tau_invariant
  have galois_root_ge_one := weil_pairing_compatibility_under_automorphism hF τ hτ₁ hτ₂ hL₁ hL₂ he₁ he₂ hcong hβ₁ h_next_bound h_quotient_map
  obtain ⟨c, hc⟩ := double_commuting_matrix_is_scalar hN h_s_eq_2.symm galois_root_ge_one.symm hX
  refine ⟨c, fun v => ?_⟩
  rw [← isomorphism_matrix_commutes he₁, hc, Matrix.smul_mulVec, Matrix.one_mulVec]

end valuation_height_bounds_3
