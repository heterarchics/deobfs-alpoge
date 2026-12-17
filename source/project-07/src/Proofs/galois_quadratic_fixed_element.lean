module
public import Proofs.torsion_embedding_lattice

@[expose] public section

namespace valuation_height_bounds_4

private lemma quadratic_root_distinct {ω : ℂ} {t n : ℤ} (omega2_eq : ω ^ 2 = t * ω - n)
    (ht : t ^ 2 < 4 * n) : ω ≠ t - ω := by
  intro h
  have h0 : ((t ^ 2 - 4 * n : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (2 * ω - t) * h - 4 * omega2_eq
  have : t ^ 2 - 4 * n = 0 := by exact_mod_cast h0
  omega

private lemma galois_inv_fixes_sigma {F : Type} [Field F] {σ : F →+* ℂ} {τ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (τ.symm : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have h : τ (σ x) = σ x := by simpa using RingHom.congr_fun hτ x
  simpa using τ.symm_apply_eq.mpr h.symm

private lemma galois_trans_fixes_sigma {F : Type} [Field F] {σ : F →+* ℂ} {τ ρ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) (hρ : (ρ : ℂ →+* ℂ).comp σ = σ) :
    ((τ.trans ρ : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have h1 : τ (σ x) = σ x := by simpa using RingHom.congr_fun hτ x
  have h2 : ρ (σ x) = σ x := by simpa using RingHom.congr_fun hρ x
  simp [h1, h2]

theorem fixed_element_in_period_pair {F : Type} [Field F] (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} {ω : ℂ}
    {t n : ℤ} (omega2_eq : ω ^ 2 = t * ω - n) (ht : t ^ 2 < 4 * n)
    (h_closure_2 : ∀ β ∈ cocycle_hom_subgroup L₁ L₂, β * ω ∈ cocycle_hom_subgroup L₁ L₂) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ cocycle_hom_subgroup L₁ L₂) (h_beta_nonzero : β₀ ≠ 0)
    (hH : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ →
      ∀ β ∈ cocycle_hom_subgroup L₁ L₂, τ β ∈ cocycle_hom_subgroup L₁ L₂)
    (hω : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω ∨ τ ω = t - ω)
    (posDef_trivial_identity : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω → ∀ β ∈ cocycle_hom_subgroup L₁ L₂, τ β = β) :
    ∃ x ∈ cocycle_hom_subgroup L₁ L₂, x ≠ 0 ∧ ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ x = x := by
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω
  · exact ⟨β₀, hβ₀, h_beta_nonzero, fun τ hτ => posDef_trivial_identity τ hτ (cubic_diophantine_bound_for_helper_fn τ hτ) β₀ hβ₀⟩
  simp only [not_forall] at cubic_diophantine_bound_for_helper_fn
  obtain ⟨τ₁, hτ₁, cubic_bound_2⟩ := cubic_diophantine_bound_for_helper_fn
  have kernel_nonzero := quadratic_root_distinct omega2_eq ht
  have h_tau_eq_3 : τ₁ ω = t - ω := (hω τ₁ hτ₁).resolve_left cubic_bound_2
  have homogeneous_component_preserved_under_move : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = t - ω →
      ∀ β ∈ cocycle_hom_subgroup L₁ L₂, τ β = τ₁ β := by
    intro τ hτ weight_extension_exists β hβ
    have hfix : (τ.trans τ₁.symm) ω = ω := by
      rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, weight_extension_exists, h_tau_eq_3]
    have := posDef_trivial_identity _ (galois_trans_fixes_sigma hτ (galois_inv_fixes_sigma hτ₁)) hfix β hβ
    rwa [RingEquiv.trans_apply, RingEquiv.symm_apply_eq] at this
  have hinv : ∀ β ∈ cocycle_hom_subgroup L₁ L₂, τ₁ (τ₁ β) = β := by
    intro β hβ
    have hfix : (τ₁.trans τ₁) ω = ω := by
      rw [RingEquiv.trans_apply, h_tau_eq_3, map_sub, map_intCast, h_tau_eq_3]
      ring
    simpa using posDef_trivial_identity _ (galois_trans_fixes_sigma hτ₁ hτ₁) hfix β hβ
  have hsum : ∀ β ∈ cocycle_hom_subgroup L₁ L₂, β + τ₁ β ∈ cocycle_hom_subgroup L₁ L₂ ∧
      ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ (β + τ₁ β) = β + τ₁ β := by
    intro β hβ
    have hβ' := hH τ₁ hτ₁ β hβ
    refine ⟨add_mem hβ hβ', fun τ hτ => ?_⟩
    rcases hω τ hτ with weight_extension_exists | weight_extension_exists
    · rw [map_add, posDef_trivial_identity τ hτ weight_extension_exists β hβ, posDef_trivial_identity τ hτ weight_extension_exists _ hβ']
    · rw [map_add, homogeneous_component_preserved_under_move τ hτ weight_extension_exists β hβ, homogeneous_component_preserved_under_move τ hτ weight_extension_exists _ hβ', hinv β hβ, add_comm]
  by_cases h0 : β₀ + τ₁ β₀ = 0
  · have h_beta_power_eq := h_closure_2 β₀ hβ₀
    obtain ⟨hmem, hfix⟩ := hsum _ h_beta_power_eq
    refine ⟨_, hmem, ?_, hfix⟩
    have h_tau_fixed_2 : τ₁ β₀ = -β₀ := by linear_combination h0
    rw [map_mul, h_tau_fixed_2, h_tau_eq_3]
    have h2 : (2 : ℂ) * ω - t ≠ 0 := fun h => kernel_nonzero (by linear_combination h)
    have : β₀ * ω + -β₀ * (t - ω) = β₀ * (2 * ω - t) := by ring
    rw [this]
    exact mul_ne_zero h_beta_nonzero h2
  · obtain ⟨hmem, hfix⟩ := hsum _ hβ₀
    exact ⟨_, hmem, h0, hfix⟩

end valuation_height_bounds_4
