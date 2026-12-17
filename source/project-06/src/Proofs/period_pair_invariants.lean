module
public import Proofs.weierstrass_p_ring_compat
public import Proofs.lattice_coset_invariants
public import Proofs.period_pair_lattice_scaling
public import Proofs.curve_point_map
public import Proofs.weierstrass_lattice_eq

@[expose] public section

namespace valuation_height_bounds_3

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} (τ : ℂ ≃+* ℂ) {L₁ L₂ : PeriodPair}

private lemma period_pair_G_eq_of_lattice_eq_valuation_height_bounds_5 {P Q : PeriodPair} (h : P.lattice = Q.lattice) (n : ℕ) :
    P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma period_pair_g2_eq_of_lattice_eq {P Q : PeriodPair} (h : P.lattice = Q.lattice) :
    P.g₂ = Q.g₂ := by
  rw [PeriodPair.g₂, PeriodPair.g₂, period_pair_G_eq_of_lattice_eq_valuation_height_bounds_5 h]

private lemma period_pair_g3_eq_of_lattice_eq {P Q : PeriodPair} (h : P.lattice = Q.lattice) :
    P.g₃ = Q.g₃ := by
  rw [PeriodPair.g₃, PeriodPair.g₃, period_pair_G_eq_of_lattice_eq_valuation_height_bounds_5 h]

private lemma ring_hom_fixes_g2 {f : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : period_pair_matches_invariants W L) (hf : W.map f = W) : f L.g₂ = L.g₂ := by
  have h := congrArg WeierstrassCurve.c₄ hf
  rw [WeierstrassCurve.map_c₄] at h
  rw [hL.1, map_div₀, h, map_ofNat]

private lemma ring_hom_fixes_g3 {f : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : period_pair_matches_invariants W L) (hf : W.map f = W) : f L.g₃ = L.g₃ := by
  have h := congrArg WeierstrassCurve.c₆ hf
  rw [WeierstrassCurve.map_c₆] at h
  rw [hL.2, map_div₀, h, map_ofNat]

private lemma g2_transfer_across_period_pairs {f : ℂ →+* ℂ} {L L' L'' : PeriodPair} {s s'' : Finset ℂ}
    (hs : lattice_coset_representatives L L' s) (hs'' : lattice_coset_representatives L L'' s'') (e : s ≃ s'')
    (he : ∀ t : s, L.weierstrassP (e t) = f (L.weierstrassP t)) (hg₂ : f L.g₂ = L.g₂) :
    L''.g₂ = f L'.g₂ := by
  rw [g2_shift_formula hs'', g2_shift_formula hs, map_add, map_sum, hg₂,
    ← Finset.sum_coe_sort s'', ← Finset.sum_coe_sort s, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [he t, map_sub, map_mul, map_mul, map_pow, map_ofNat, map_ofNat, hg₂]

private lemma g3_transfer_across_period_pairs {f : ℂ →+* ℂ} {L L' L'' : PeriodPair} {s s'' : Finset ℂ}
    (hs : lattice_coset_representatives L L' s) (hs'' : lattice_coset_representatives L L'' s'') (e : s ≃ s'')
    (he : ∀ t : s, L.weierstrassP (e t) = f (L.weierstrassP t)) (hg₂ : f L.g₂ = L.g₂)
    (hg₃ : f L.g₃ = L.g₃) : L''.g₃ = f L'.g₃ := by
  rw [g3_shift_formula hs'', g3_shift_formula hs, map_add, map_sum, hg₃,
    ← Finset.sum_coe_sort s'', ← Finset.sum_coe_sort s, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [he t, map_sub, map_mul, map_pow, map_ofNat, hg₂, hg₃]

private lemma weierstrass_p_map_compat {f : ℂ →+* ℂ} {W W' : WeierstrassCurve ℂ}
    (h : W.map f = W') {L L₁ : PeriodPair} {t u : ℂ}
    (hu : weierstrass_point_map (W.map f) L₁ u = affine_point_map_field_hom f (weierstrass_point_map W L t)) :
    weierstrass_point_map W' L₁ u = point_map_of_curve_eq f h (weierstrass_point_map W L t) := by
  subst h
  exact hu

theorem galois_weierstrass_p_transfer (hF : weierstrass_p_surjectivity_and_fiber_structure) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁)
    (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂) (hL₁ : period_pair_matches_invariants W₁ L₁)
    (hL₂ : period_pair_matches_invariants W₂ L₂) {L' : PeriodPair} {β : ℂ} (hβ : β ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L₂.lattice) {s : Finset ℂ} (hs : lattice_coset_representatives L₁ L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), (∀ z, z ∈ L''.lattice ↔ τ β * z ∈ L₂.lattice) ∧
      lattice_coset_representatives L₁ L'' s'' ∧ ∃ e : s ≃ s'', ∀ t : s,
        weierstrass_point_map W₁ L₁ (e t) = point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₁ (weierstrass_point_map W₁ L₁ t) := by
  have h_period_match : period_pair_matches_invariants (W₁.map (τ : ℂ →+* ℂ)) L₁ := by rw [hτ₁]; exact hL₁
  obtain ⟨L'', s'', hs'', e, he⟩ := weierstrass_p_finset_equiv hF (τ : ℂ →+* ℂ) hL₁ h_period_match hs
  have hg₂ := ring_hom_fixes_g2 hL₁ hτ₁
  have hg₃ := ring_hom_fixes_g3 hL₁ hτ₁
  have h₂ := g2_transfer_across_period_pairs hs hs'' e (fun t ↦ (he t).1) hg₂
  have h₃ := g3_transfer_across_period_pairs hs hs'' e (fun t ↦ (he t).1) hg₂ hg₃
  obtain ⟨L₀, l_nonneg, h_scaling_witness, h_period_scaling, -⟩ := period_pair_scaling_existence L₂ hβ
  have h_det_bound : L'.lattice = L₀.lattice := by
    ext z
    rw [hL', l_nonneg]
  have h_tau_fixed_2 : τ β ≠ 0 := (map_ne_zero τ).mpr hβ
  obtain ⟨L₃, l3_def, g2_le_g3, h_scaling, -⟩ := period_pair_scaling_existence L₂ h_tau_fixed_2
  have lattice_eq_3 : L''.lattice = L₃.lattice := by
    refine lattice_eq_of_g2_g3 ?_ ?_
    · rw [h₂, period_pair_g2_eq_of_lattice_eq h_det_bound, h_scaling_witness, map_mul, map_pow,
        ring_hom_fixes_g2 hL₂ hτ₂, g2_le_g3]
      rfl
    · rw [h₃, period_pair_g3_eq_of_lattice_eq h_det_bound, h_period_scaling, map_mul, map_pow,
        ring_hom_fixes_g3 hL₂ hτ₂, h_scaling]
      rfl
  refine ⟨L'', s'', fun z ↦ by rw [lattice_eq_3, l3_def], hs'', e, fun t ↦ ?_⟩
  exact weierstrass_p_map_compat hτ₁ (he t).2

theorem galois_preserves_lattice_membership_valuation_height_bounds_5 (hF : weierstrass_p_surjectivity_and_fiber_structure) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁)
    (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂) (hL₁ : period_pair_matches_invariants W₁ L₁)
    (hL₂ : period_pair_matches_invariants W₂ L₂) {β : ℂ} (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) :
    ∀ ω ∈ L₁.lattice, τ β * ω ∈ L₂.lattice := by
  rcases eq_or_ne β 0 with rfl | beta_ne_zero
  · intro ω _
    rw [map_zero, zero_mul]
    exact zero_mem _
  obtain ⟨L', hL', -⟩ := period_pair_scaling_existence L₂ beta_ne_zero
  obtain ⟨s, hs⟩ := lattice_inclusion_finite_decomp (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', h_lattice_ext, hs'', -⟩ := galois_weierstrass_p_transfer τ hF hτ₁ hτ₂ hL₁ hL₂ beta_ne_zero hL' hs
  exact fun ω hω ↦ (h_lattice_ext ω).mp (hs''.1 hω)

end valuation_height_bounds_3
