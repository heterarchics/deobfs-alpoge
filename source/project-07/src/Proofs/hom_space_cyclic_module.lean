module
public import Proofs.torsion_embedding_lattice
public import Proofs.lattice_containment_index
public import Proofs.period_pair_lattice_scaling

@[expose] public section

namespace valuation_height_bounds_4

theorem homomorphism_space_is_cyclic {L₁ L₂ : PeriodPair}
    (multi_index_state_construction : ∀ γ : ℂ, (∀ ω ∈ L₁.lattice, γ * ω ∈ L₁.lattice) → ∃ n : ℤ, γ = n) {α : ℂ}
    (hα : α ∈ cocycle_hom_subgroup L₁ L₂) (hα0 : α ≠ 0) :
    ∃ β₀ ∈ cocycle_hom_subgroup L₁ L₂, β₀ ≠ 0 ∧ ∀ β ∈ cocycle_hom_subgroup L₁ L₂, ∃ n : ℤ, β = n * β₀ := by
  obtain ⟨L', hL', -⟩ := period_pair_scaling_existence L₂ hα0
  obtain ⟨n, hn, scaled_bound_lower⟩ := lattice_containment_index_valuation_height_bounds_5 (L := L₁) (L' := L') fun ω hω ↦
    (hL' ω).mpr (hα ω hω)
  have quadratic_form_real_part_nonnegativity : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set u : ℂ := α / n with hu
  have hu0 : u ≠ 0 := div_ne_zero hα0 quadratic_form_real_part_nonnegativity
  have hint : ∀ β ∈ cocycle_hom_subgroup L₁ L₂, ∃ k : ℤ, β = k * u := by
    intro β hβ
    obtain ⟨k, hk⟩ := multi_index_state_construction (n * β / α) fun ω hω ↦ by
      have hmem : β * ω / α ∈ L'.lattice := (hL' _).mpr (by
        rw [mul_div_cancel₀ _ hα0]; exact hβ ω hω)
      have := scaled_bound_lower _ hmem
      rwa [show (n : ℂ) * β / α * ω = n * (β * ω / α) by ring]
    refine ⟨k, ?_⟩
    rw [← hk, hu]
    field_simp
  let f : ℤ →+ ℂ := (AddMonoidHom.mulRight u).comp (Int.castAddHom ℂ)
  have hf : ∀ k : ℤ, f k = k * u := fun k ↦ rfl
  obtain ⟨k₀, hk₀⟩ := Int.subgroup_cyclic ((cocycle_hom_subgroup L₁ L₂).comap f)
  rw [← AddSubgroup.zmultiples_eq_closure] at hk₀
  have h_k0_in_comap : k₀ ∈ (cocycle_hom_subgroup L₁ L₂).comap f := hk₀ ▸ AddSubgroup.mem_zmultiples k₀
  refine ⟨k₀ * u, by simpa [hf] using h_k0_in_comap, ?_, ?_⟩
  · refine mul_ne_zero ?_ hu0
    rintro h0
    have n_in_comap : (n : ℤ) ∈ (cocycle_hom_subgroup L₁ L₂).comap f := by
      rw [AddSubgroup.mem_comap, hf]
      have : ((n : ℤ) : ℂ) * u = α := by rw [hu]; push_cast; field_simp
      rwa [this]
    rw [hk₀, Int.cast_eq_zero.mp h0, AddSubgroup.mem_zmultiples_iff] at n_in_comap
    obtain ⟨m, hm⟩ := n_in_comap
    simp at hm
    omega
  · intro β hβ
    obtain ⟨k, rfl⟩ := hint β hβ
    have h_k_in_range : k ∈ (cocycle_hom_subgroup L₁ L₂).comap f := by simpa [hf] using hβ
    rw [hk₀, AddSubgroup.mem_zmultiples_iff] at h_k_in_range
    obtain ⟨m, rfl⟩ := h_k_in_range
    exact ⟨m, by push_cast [smul_eq_mul]; ring⟩

end valuation_height_bounds_4
