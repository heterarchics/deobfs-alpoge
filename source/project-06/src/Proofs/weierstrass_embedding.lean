module
public import Proofs.weierstrass_invariant_transfer
public import Proofs.alg_closed_field_iso
public import Proofs.weierstrass_lattice_eq

@[expose] public section

namespace valuation_height_bounds_3

theorem weierstrass_curve_embedding_property (hU : existence_of_period_pair_valuation_height_bounds_5_2) (hF : weierstrass_p_surjectivity_and_fiber_structure) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (h : has_complex_multiplication W σ) : cm_by_integer_multiplication W := by
  intro σ' L hL α hα
  obtain ⟨τ, hτ⟩ := exists_ring_equiv_conjugating_embeddings σ' σ
  have hcomp : (τ : ℂ →+* ℂ).comp σ' = σ := RingHom.ext hτ
  have hm := lattice_inclusion_automorphism_invariance_main hU hF F W W σ' α τ hΔ hΔ ⟨L, L, hL, hL, hα⟩
  rw [hcomp] at hm
  obtain ⟨L₁, L₂, h₁, h₂, hmul⟩ := hm
  have h_det_bound : L₂.lattice = L₁.lattice :=
    lattice_eq_of_g2_g3 (h₂.1.trans h₁.1.symm) (h₂.2.trans h₁.2.symm)
  obtain ⟨n, hn⟩ := h L₁ h₁ (τ α) fun ω hω => h_det_bound ▸ hmul ω hω
  refine ⟨n, ?_⟩
  have := congrArg τ.symm hn
  simpa using this

end valuation_height_bounds_3
