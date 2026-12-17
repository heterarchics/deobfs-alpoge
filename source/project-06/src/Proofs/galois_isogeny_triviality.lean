module
public import Proofs.weierstrass_sigma_pairing
public import Proofs.commuting_matrix_scalar
public import Proofs.lattice_contraction_root

@[expose] public section

namespace valuation_height_bounds_3

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem galois_action_triviality (hF : weierstrass_p_surjectivity_and_fiber_structure) (hL₁ : period_pair_matches_invariants W₁ L₁)
    (hL₂ : period_pair_matches_invariants W₂ L₂) (hp : 3 ≤ p) (he₁ : is_full_p_torsion_embedding W₁ p e₁)
    (he₂ : is_full_p_torsion_embedding W₂ p e₂) {ω : ℂ} (h_orthogonal_nilpotent_2 : ω ∈ cocycle_hom_subgroup L₁ L₁)
    {h_add_hom : W₁.toAffine.Point →+ W₁.toAffine.Point}
    (h_proj_equiv : ∀ z, h_add_hom (weierstrass_point_map W₁ L₁ z) = weierstrass_point_map W₁ L₁ (ω * z))
    (hV : ∀ β ∈ cocycle_hom_subgroup L₁ L₂, ∀ Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point,
      (∀ z, Ψ (weierstrass_point_map W₁ L₁ z) = weierstrass_point_map W₂ L₂ (β * z)) →
        ∃ a b : ZMod p, torsion_embedding_matrix e₁ e₂ Ψ = a • 1 + b • torsion_embedding_matrix e₁ e₁ h_add_hom)
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hcong : ∀ a b, point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) (weight_extension_exists : τ ω = ω) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ cocycle_hom_subgroup L₁ L₂) (h_beta_nonzero : β₀ ≠ 0) {u : ℂ} (hu : u ^ 12 = 1)
    (huH : ∀ β ∈ cocycle_hom_subgroup L₁ L₂, τ β = u * β) : ∀ β ∈ cocycle_hom_subgroup L₁ L₂, τ β = β := by
  classical
  set R := torsion_embedding_matrix e₁ e₁ (point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₁)
  set N := torsion_embedding_matrix e₁ e₁ h_add_hom
  have h_s_eq_2 : Commute R N := by
    have h := weil_pairing_compatibility_under_automorphism hF τ hτ₁ hτ₁ hL₁ hL₁ he₁ he₁ (fun _ _ h ↦ h) h_orthogonal_nilpotent_2 h_proj_equiv
      (ker_cod_restrict := h_add_hom) (by simpa [weight_extension_exists] using h_proj_equiv)
    exact h.symm
  have h_galois_scaling : IsUnit R := by
    refine Matrix.mulVec_injective_iff_isUnit.1 fun a b hab ↦ he₁.1 ?_
    apply point_map_injective_valuation_height_bounds_5_3 (τ : ℂ →+* ℂ) hτ₁
    rw [← isomorphism_matrix_commutes he₁, ← isomorphism_matrix_commutes he₁, hab]
  have key : ∀ β ∈ cocycle_hom_subgroup L₁ L₂, (τ β - β) / p ∈ cocycle_hom_subgroup L₁ L₂ := by
    intro β hβ
    have hβ' : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice := hβ
    obtain ⟨Ψ, hΨ⟩ := weierstrass_lattice_hom_induced_by_scalar hF hL₁ hL₂ hβ'
    obtain ⟨ker_cod_restrict, injectivity_proof⟩ := weierstrass_lattice_hom_induced_by_scalar hF hL₁ hL₂
      (galois_preserves_lattice_membership_valuation_height_bounds_5 (τ := τ) hF hτ₁ hτ₂ hL₁ hL₂ hβ')
    have hconj := weil_pairing_compatibility_under_automorphism hF τ hτ₁ hτ₂ hL₁ hL₂ he₁ he₂ hcong hβ hΨ injectivity_proof
    obtain ⟨a, b, hab⟩ := hV β hβ Ψ hΨ
    have hcomm : Commute R (torsion_embedding_matrix e₁ e₂ Ψ) := by
      rw [hab]
      exact ((Commute.one_right R).smul_right a).add_right (h_s_eq_2.smul_right b)
    have hM : torsion_embedding_matrix e₁ e₂ ker_cod_restrict = torsion_embedding_matrix e₁ e₂ Ψ :=
      h_galois_scaling.mul_right_cancel (hconj.trans hcomm.eq)
    have hD : ∀ z, (ker_cod_restrict - Ψ) (weierstrass_point_map W₁ L₁ z) = weierstrass_point_map W₂ L₂ ((τ β - β) * z) := by
      intro z
      rw [AddMonoidHom.sub_apply, hΨ, injectivity_proof, sub_mul]
      exact (map_sub (add_monoid_hom_to_points hF hL₂) _ _).symm
    refine (weierstrass_sigma_vanishing_iff_rational hF hL₁ hL₂ he₁ hD).1 fun a ↦ ?_
    rw [AddMonoidHom.sub_apply, ← isomorphism_matrix_commutes he₂, ← isomorphism_matrix_commutes he₂, hM,
      sub_self]
  have hu1 : u = 1 := twelfth_root_of_unity_is_one hp hu
    (fun β hβ ↦ by simpa [huH β hβ] using key β hβ) hβ₀ h_beta_nonzero
  intro β hβ
  rw [huH β hβ, hu1, one_mul]

end valuation_height_bounds_3
