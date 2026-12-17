module
public import Proofs.torsion_embedding_lattice
public import Proofs.lattice_containment_index
public import Proofs.period_pair_lattice_scaling

@[expose] public section

namespace valuation_height_bounds_3

theorem period_pair_lattice_relation {L₁ L₂ : PeriodPair} {ω : ℂ}
    (hω : ∀ γ ∈ cocycle_hom_subgroup L₁ L₁, ∃ a b : ℤ, γ = a + b * ω) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ cocycle_hom_subgroup L₁ L₂) (h_beta_nonzero : β₀ ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ β ∈ cocycle_hom_subgroup L₁ L₂, ∃ a b : ℤ, (N : ℂ) * β = (a + b * ω) * β₀ := by
  obtain ⟨L', hL', -⟩ := period_pair_scaling_existence L₂ h_beta_nonzero
  obtain ⟨N, hN, h_intro_11⟩ := lattice_containment_index_valuation_height_bounds_5 (L := L₁) (L' := L') fun z hz ↦
    (hL' z).mpr (hβ₀ z hz)
  refine ⟨N, hN, fun β hβ ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hω (N * β / β₀) fun z hz ↦ by
    have hmem : β * z / β₀ ∈ L'.lattice := (hL' _).mpr (by
      rw [mul_div_cancel₀ _ h_beta_nonzero]; exact hβ z hz)
    have := h_intro_11 _ hmem
    rwa [show (N : ℂ) * β / β₀ * z = N * (β * z / β₀) by ring]
  refine ⟨a, b, ?_⟩
  rw [← hab]
  field_simp

end valuation_height_bounds_3
