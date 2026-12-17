module
public import Proofs.lattice_coset_invariants
public import Proofs.period_pair_lattice_scaling
public import Proofs.weierstrass_p_ring_compat
public import Proofs.lattice_torsion_decomp

@[expose] public section

namespace valuation_height_bounds_4

private theorem weierstrass_g_invariants_ring_hom_transfer (τ : ℂ →+* ℂ) {L L' M M' : PeriodPair}
    {s s'' : Finset ℂ} (hs : lattice_coset_representatives L L' s) (hs'' : lattice_coset_representatives M M' s'') (e : s ≃ s'')
    (he : ∀ t : s, M.weierstrassP (e t) = τ (L.weierstrassP t)) (h₂ : M.g₂ = τ L.g₂)
    (h₃ : M.g₃ = τ L.g₃) : M'.g₂ = τ L'.g₂ ∧ M'.g₃ = τ L'.g₃ := by
  constructor
  · rw [g2_shift_formula hs'', g2_shift_formula hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, map_sub, map_mul, map_pow, map_ofNat]
  · rw [g3_shift_formula hs'', g3_shift_formula hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, h₃, map_sub, map_mul, map_pow, map_ofNat]

theorem lattice_inclusion_automorphism_invariance_main (hU : existence_of_period_pair_valuation_height_bounds_5_2) (hF : weierstrass_p_surjectivity_and_fiber_structure) : lattice_inclusion_automorphism_invariance := by
  intro F _ _ W₁ W₂ σ α τ hΔ₁ delta_ne_zero ⟨L₁, L₂, hL₁, hL₂, hmul⟩
  have h_disc_ne_zero_3 : (W₁.map ((τ : ℂ →+* ℂ).comp σ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hΔ₁
  have discriminant_nonzero_2 : (W₂.map ((τ : ℂ →+* ℂ).comp σ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 delta_ne_zero
  obtain ⟨M₁, hM₁⟩ := hU _ h_disc_ne_zero_3
  rcases eq_or_ne α 0 with rfl | hα
  · obtain ⟨M₂, hM₂⟩ := hU _ discriminant_nonzero_2
    refine ⟨M₁, M₂, hM₁, hM₂, fun ω _ => ?_⟩
    rw [map_zero, zero_mul]
    exact zero_mem _
  obtain ⟨L', scaled_lattice_iff, h_period_pair_scaling, period_scaling_bound, -⟩ := period_pair_scaling_existence L₂ hα
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω => (scaled_lattice_iff ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := lattice_inclusion_finite_decomp hle
  rw [← WeierstrassCurve.map_map] at hM₁
  obtain ⟨L'', s'', hs'', e, he⟩ := weierstrass_p_finset_equiv hF (τ : ℂ →+* ℂ) hL₁ hM₁ hs
  have h_tau_ne_zero_2 : τ α ≠ 0 := (map_ne_zero _).2 hα
  have h₂ : M₁.g₂ = τ L₁.g₂ := by
    rw [hM₁.1, hL₁.1, WeierstrassCurve.map_c₄, map_div₀, map_ofNat]
    rfl
  have h₃ : M₁.g₃ = τ L₁.g₃ := by
    rw [hM₁.2, hL₁.2, WeierstrassCurve.map_c₆, map_div₀, map_ofNat]
    rfl
  obtain ⟨h_transfer, g_invariants_transfer⟩ := weierstrass_g_invariants_ring_hom_transfer (τ : ℂ →+* ℂ) hs hs'' e
    (fun t => (he t).1) h₂ h₃
  obtain ⟨M₂, h_period_pair, scaling_bound, scaling_witness, -⟩ := period_pair_scaling_existence L'' (inv_ne_zero h_tau_ne_zero_2)
  rw [WeierstrassCurve.map_map] at hM₁
  refine ⟨M₁, M₂, hM₁, ⟨?_, ?_⟩, fun ω hω => ?_⟩
  · rw [scaling_bound, h_transfer, h_period_pair_scaling, hL₂.1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₄,
      RingHom.comp_apply, RingHom.coe_coe, map_mul, map_pow, map_div₀, map_ofNat]
    field_simp
  · rw [scaling_witness, g_invariants_transfer, period_scaling_bound, hL₂.2, WeierstrassCurve.map_c₆, WeierstrassCurve.map_c₆,
      RingHom.comp_apply, RingHom.coe_coe, map_mul, map_pow, map_div₀, map_ofNat]
    field_simp
  · rw [h_period_pair, ← mul_assoc, inv_mul_cancel₀ h_tau_ne_zero_2, one_mul]
    exact hs''.1 hω

end valuation_height_bounds_4
