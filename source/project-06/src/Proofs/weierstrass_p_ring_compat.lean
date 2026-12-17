module
public import Proofs.intermediate_period_lattice
public import Proofs.lattice_quotient_projection
public import Proofs.weierstrass_curve_equiv

@[expose] public section

namespace valuation_height_bounds_3

private theorem weierstrass_p_ring_hom_compat (hF : weierstrass_p_surjectivity_and_fiber_structure) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L L₁ : PeriodPair} (hL : period_pair_matches_invariants W L)
    (hL₁ : period_pair_matches_invariants (W.map τ) L₁) {t u : ℂ} (ht : t ∉ L.lattice) (hu : u ∉ L₁.lattice)
    (h : weierstrass_point_map (W.map τ) L₁ u = affine_point_map_field_hom τ (weierstrass_point_map W L t)) :
    L₁.weierstrassP u = τ (L.weierstrassP t) := by
  obtain ⟨h₁, e₁⟩ := nonzero_image_off_lattice hF hL ht
  obtain ⟨h₂, e₂⟩ := nonzero_image_off_lattice hF hL₁ hu
  rw [e₁, e₂] at h
  simp only [affine_point_map_field_hom] at h
  injection h with hx
  simp only [weierstrass_x_coord_valuation_height_bounds_5_2, map_sub, map_div₀, WeierstrassCurve.map_b₂, map_ofNat] at hx
  linear_combination hx

theorem weierstrass_p_finset_equiv (hF : weierstrass_p_surjectivity_and_fiber_structure) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L L₁ L' : PeriodPair} {s : Finset ℂ} (hL : period_pair_matches_invariants W L)
    (hL₁ : period_pair_matches_invariants (W.map τ) L₁) (hs : lattice_coset_representatives L L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), lattice_coset_representatives L₁ L'' s'' ∧
      ∃ e : s ≃ s'', ∀ t : s, L₁.weierstrassP (e t) = τ (L.weierstrassP t) ∧
        weierstrass_point_map (W.map τ) L₁ (e t) = affine_point_map_field_hom τ (weierstrass_point_map W L t) := by
  obtain ⟨existence_n_tau, aeval_membership, h_injective_3, h_prop_2⟩ := hs
  obtain ⟨n, hn, norm_mul_2⟩ := lattice_containment_index_valuation_height_bounds_5 existence_n_tau
  let P := add_monoid_hom_to_points hF hL
  let P₁ := add_monoid_hom_to_points hF hL₁
  let Φ : W.toAffine.Point →+ (W.map τ).toAffine.Point := affine_point_add_equiv τ
  have hP0 : ∀ z, P z = 0 ↔ z ∈ L.lattice := kernel_equals_lattice hF hL
  have h_p1_ne_zero : ∀ z, P₁ z = 0 ↔ z ∈ L₁.lattice := kernel_equals_lattice hF hL₁
  have hΦ : Function.Injective Φ := map_injective_valuation_height_bounds_5 τ
  let M : AddSubgroup ℂ := ((L'.lattice.toAddSubgroup.map P).map Φ).comap P₁
  have h_nonzero_support_iff : ∀ z, z ∈ M ↔ ∃ y ∈ L'.lattice, Φ (P y) = P₁ z := by
    intro z
    simp only [M, AddSubgroup.mem_comap, AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
      exact ⟨y, hy, h⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨_, ⟨y, hy, rfl⟩, h⟩
  have h_extend_scalars_2 : ∀ x ∈ L₁.lattice, x ∈ M := fun x hx =>
    (h_nonzero_support_iff x).2 ⟨0, zero_mem _, by rw [map_zero, map_zero, (h_p1_ne_zero x).2 hx]⟩
  have hM : ∀ x ∈ M, (n : ℂ) * x ∈ L₁.lattice := by
    intro x hx
    obtain ⟨y, hy, h⟩ := (h_nonzero_support_iff x).1 hx
    rw [← h_p1_ne_zero, ← nsmul_eq_mul, map_nsmul, ← h, ← map_nsmul, ← map_nsmul, nsmul_eq_mul,
      (hP0 _).2 (norm_mul_2 y hy), map_zero]
  obtain ⟨L'', h_lattice_ext⟩ := intermediate_lattice_exists L₁ M hn h_extend_scalars_2 hM
  choose e he using fun t : ℂ =>
    surjective_affine_map hF hL₁ (affine_point_map_field_hom τ (weierstrass_point_map W L t))
  have coroot_commutes_with_other_e : ∀ t, P₁ (e t) = Φ (P t) := he
  have v_le_bound_expr : ∀ t t', P₁ (e t) = P₁ (e t') → t - t' ∈ L.lattice := by
    intro t t' h
    rw [coroot_commutes_with_other_e, coroot_commutes_with_other_e] at h
    rw [← hP0, map_sub, hΦ h, sub_self]
  have hnot : ∀ t ∈ s, e t ∉ L₁.lattice := by
    intro t ht h
    apply (aeval_membership t ht).2
    rw [← hP0]
    apply hΦ
    rw [map_zero, ← coroot_commutes_with_other_e, (h_p1_ne_zero _).2 h]
  have e_injective_3 : ∀ t ∈ s, ∀ t' ∈ s, e t = e t' → t = t' := fun t ht t' ht' h =>
    h_injective_3 t ht t' ht' (v_le_bound_expr t t' (by rw [h]))
  refine ⟨L'', s.image e, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun x hx => (h_lattice_ext x).2 (h_extend_scalars_2 x hx)
  · simp only [Finset.mem_image]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(h_lattice_ext _).2 ((h_nonzero_support_iff _).2 ⟨t, (aeval_membership t ht).1, (coroot_commutes_with_other_e t).symm⟩), hnot t ht⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ h
    rw [h_injective_3 t ht t' ht' (v_le_bound_expr t t' ?_)]
    rw [← sub_eq_zero, ← map_sub, (h_p1_ne_zero _).2 h]
  · intro z hz
    obtain ⟨y, hy, h⟩ := (h_nonzero_support_iff z).1 ((h_lattice_ext z).1 hz)
    rcases h_prop_2 y hy with hyL | ⟨t, ht, specialization_transfer_preservation_polynomial_evaluation_and_n⟩
    · left
      rw [← h_p1_ne_zero, ← h, (hP0 y).2 hyL, map_zero]
    · right
      refine ⟨e t, Finset.mem_image_of_mem e ht, ?_⟩
      rw [← h_p1_ne_zero, map_sub, ← h, coroot_commutes_with_other_e, ← map_sub, ← map_sub, (hP0 _).2 specialization_transfer_preservation_polynomial_evaluation_and_n, map_zero]
  · refine ⟨Equiv.ofBijective (fun t : s => ⟨e t, Finset.mem_image_of_mem e t.2⟩) ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨t, ht⟩ ⟨t', ht'⟩ h
      exact Subtype.ext (e_injective_3 t ht t' ht' (congrArg Subtype.val h))
    · rintro ⟨_, h⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨t, ht⟩
      exact ⟨weierstrass_p_ring_hom_compat hF τ hL hL₁ (aeval_membership t ht).2 (hnot t ht) (he t),
        he t⟩

end valuation_height_bounds_3
