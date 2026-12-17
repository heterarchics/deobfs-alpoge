module
public import Proofs.torsion_pairing_matrix
public import Proofs.weierstrass_p_equivariance

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem weierstrass_sigma_vanishing_iff_rational (hF : weierstrass_p_surjectivity_and_fiber_structure) (hL₁ : period_pair_matches_invariants W₁ L₁)
    (hL₂ : period_pair_matches_invariants W₂ L₂) (he₁ : is_full_p_torsion_embedding W₁ p e₁) {β : ℂ}
    {Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (weierstrass_point_map W₁ L₁ z) = weierstrass_point_map W₂ L₂ (β * z)) :
    (∀ a, Ψ (e₁ a) = 0) ↔ β / p ∈ cocycle_hom_subgroup L₁ L₂ := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ z, p • weierstrass_point_map W₁ L₁ z = weierstrass_point_map W₁ L₁ (p * z) := fun z ↦ by
    rw [← nsmul_eq_mul]
    exact (map_nsmul (add_monoid_hom_to_points hF hL₁) p z).symm
  constructor
  · intro h
    change ∀ ω ∈ L₁.lattice, β / p * ω ∈ L₂.lattice
    intro ω hω
    have hT : p • weierstrass_point_map W₁ L₁ (ω / p) = 0 := by
      rw [aeval_scaling_homogeneous_norm_and_integral_dependence, mul_div_cancel₀ _ hp0]
      exact (kernel_equals_lattice hF hL₁ _).2 hω
    obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.1 (he₁.2 _ hT)
    have h0 := h a
    rw [ha, hΨ, kernel_equals_lattice hF hL₂] at h0
    rwa [div_mul_eq_mul_div, mul_div_assoc]
  · intro hm a
    have hm' : ∀ ω ∈ L₁.lattice, β / p * ω ∈ L₂.lattice := hm
    have hT : p • e₁ a = 0 := by
      rw [← map_nsmul]
      convert map_zero e₁
      funext i
      simp [nsmul_eq_mul]
    obtain ⟨z, hz⟩ := surjective_affine_map hF hL₁ (e₁ a)
    rw [← hz, aeval_scaling_homogeneous_norm_and_integral_dependence, kernel_equals_lattice hF hL₁] at hT
    rw [← hz, hΨ, kernel_equals_lattice hF hL₂]
    have h1 := hm' _ hT
    rwa [← mul_assoc, div_mul_cancel₀ β hp0] at h1

theorem weil_pairing_compatibility_under_automorphism (hF : weierstrass_p_surjectivity_and_fiber_structure) (τ : ℂ ≃+* ℂ)
    (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hL₁ : period_pair_matches_invariants W₁ L₁) (hL₂ : period_pair_matches_invariants W₂ L₂)
    (he₁ : is_full_p_torsion_embedding W₁ p e₁) (he₂ : is_full_p_torsion_embedding W₂ p e₂)
    (hcong : ∀ a b, point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) {β : ℂ} (hβ : β ∈ cocycle_hom_subgroup L₁ L₂)
    {Ψ ker_cod_restrict : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (weierstrass_point_map W₁ L₁ z) = weierstrass_point_map W₂ L₂ (β * z))
    (injectivity_proof : ∀ z, ker_cod_restrict (weierstrass_point_map W₁ L₁ z) = weierstrass_point_map W₂ L₂ (τ β * z)) :
    torsion_embedding_matrix e₁ e₂ ker_cod_restrict * torsion_embedding_matrix e₁ e₁ (point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₁) =
      torsion_embedding_matrix e₁ e₁ (point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₁) * torsion_embedding_matrix e₁ e₂ Ψ := by
  have hβ' : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice := hβ
  have hR : torsion_embedding_matrix e₂ e₂ (point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₂) =
      torsion_embedding_matrix e₁ e₁ (point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₁) := by
    ext i j
    have h₁ := (isomorphism_matrix_commutes (e₁ := e₁) he₁
      (point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₁) (Pi.single j 1)).symm
    have h₂ := isomorphism_matrix_commutes (e₁ := e₂) he₂ (point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₂) (Pi.single j 1)
    rw [hcong _ _ h₁] at h₂
    simpa [Matrix.mulVec_single] using congrFun (he₂.1 h₂) i
  have hcomp : (point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₂).comp Ψ = ker_cod_restrict.comp (point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₁) :=
    AddMonoidHom.ext (point_map_commutes_with_tau hF τ hτ₁ hτ₂ hL₁ hL₂ hβ' hΨ injectivity_proof)
  rw [← pairing_composition_multiplicative he₁ he₂, ← hcomp, pairing_composition_multiplicative he₂ he₂, hR]

end valuation_height_bounds_4
