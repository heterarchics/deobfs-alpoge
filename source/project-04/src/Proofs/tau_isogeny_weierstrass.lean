module
public import Proofs.weierstrass_p_ring_compat
public import Proofs.lattice_coset_invariants
public import Proofs.period_pair_lattice_scaling
public import Proofs.weierstrass_p_lattice
public import Proofs.lattice_torsion_decomp
public import Proofs.curve_point_map
public import Proofs.weierstrass_lattice_eq

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open WeierstrassCurve WeierstrassCurve.Affine

private lemma periodPair_G_eq_of_lattice_eq {P Q : PeriodPair} (h : P.lattice = Q.lattice) (n : ℕ) :
    P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma mapped_periodPair_g2_g3_eq {τ : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L M : PeriodPair}
    (hL : period_pair_matches_invariants W L) (hM : period_pair_matches_invariants (W.map τ) M) :
    M.g₂ = τ L.g₂ ∧ M.g₃ = τ L.g₃ := by
  rw [hM.1, hM.2, hL.1, hL.2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, map_div₀, map_div₀,
    map_ofNat, map_ofNat]
  exact ⟨rfl, rfl⟩

private lemma mapped_periodPair_g2_g3_from_finset (τ : ℂ →+* ℂ) {L L' M M' : PeriodPair}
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

private lemma exists_compatible_mapped_periodPair (hF : weierstrass_p_surjectivity_and_fiber_structure) (τ : ℂ ≃+* ℂ)
    {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ M₁ M₂ L' : PeriodPair} (hL₁ : period_pair_matches_invariants W₁ L₁)
    (hL₂ : period_pair_matches_invariants W₂ L₂) (hM₁ : period_pair_matches_invariants (W₁.map (τ : ℂ →+* ℂ)) M₁)
    (hM₂ : period_pair_matches_invariants (W₂.map (τ : ℂ →+* ℂ)) M₂) {β : ℂ} (hβ : β ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L₂.lattice) {s : Finset ℂ} (hs : lattice_coset_representatives L₁ L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), (∀ z, z ∈ L''.lattice ↔ τ β * z ∈ M₂.lattice) ∧
      lattice_coset_representatives M₁ L'' s'' ∧ ∃ e : s ≃ s'', ∀ t : s,
        M₁.weierstrassP (e t) = τ (L₁.weierstrassP t) ∧
          shift_vector (W₁.map (τ : ℂ →+* ℂ)) M₁ (e t) =
            affine_point_map_field_hom (τ : ℂ →+* ℂ) (shift_vector W₁ L₁ t) := by
  obtain ⟨L'', s'', hs'', e, he⟩ := weierstrass_p_finset_equiv hF (τ : ℂ →+* ℂ) hL₁ hM₁ hs
  obtain ⟨hg₂, hg₃⟩ := mapped_periodPair_g2_g3_eq hL₁ hM₁
  obtain ⟨hm₂, h_common_multiple⟩ := mapped_periodPair_g2_g3_eq hL₂ hM₂
  obtain ⟨h₂, h₃⟩ := mapped_periodPair_g2_g3_from_finset (τ : ℂ →+* ℂ) hs hs'' e (fun t ↦ (he t).1) hg₂ hg₃
  obtain ⟨L₀, l_nonneg, h_scaling_witness, h_period_scaling, -⟩ := period_pair_scaling_existence L₂ hβ
  have h_det_bound : L'.lattice = L₀.lattice := by
    ext z
    rw [hL', l_nonneg]
  have h_tau_fixed_2 : τ β ≠ 0 := (map_ne_zero τ).mpr hβ
  obtain ⟨L₃, l3_def, g2_le_g3, h_scaling_2, -⟩ := period_pair_scaling_existence M₂ h_tau_fixed_2
  have lattice_eq_2 : L''.lattice = L₃.lattice := by
    have lift_up_eq_zeta : L'.g₂ = L₀.g₂ := by rw [PeriodPair.g₂, PeriodPair.g₂, periodPair_G_eq_of_lattice_eq h_det_bound]
    have last_component_5 : L'.g₃ = L₀.g₃ := by rw [PeriodPair.g₃, PeriodPair.g₃, periodPair_G_eq_of_lattice_eq h_det_bound]
    refine lattice_eq_of_g2_g3 ?_ ?_
    · rw [h₂, lift_up_eq_zeta, h_scaling_witness, g2_le_g3, hm₂, map_mul, map_pow]
      rfl
    · rw [h₃, last_component_5, h_period_scaling, h_scaling_2, h_common_multiple, map_mul, map_pow]
      rfl
  exact ⟨L'', s'', fun z ↦ by rw [lattice_eq_2, l3_def], hs'', e, he⟩

private lemma wp_deriv_equiv_under_map (τ : ℂ →+* ℂ) (W : WeierstrassCurve ℂ) (L M : PeriodPair)
    (u v : ℂ) :
    weierstrass_x_coord_valuation_height_bounds_5_2 (W.map τ) M u = τ (weierstrass_x_coord_valuation_height_bounds_5_2 W L v) ∧ weierstrass_y_coord_valuation_height_bounds_5_2 (W.map τ) M u = τ (weierstrass_y_coord_valuation_height_bounds_5_2 W L v) ↔
      M.weierstrassP u = τ (L.weierstrassP v) ∧
        M.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  simp only [weierstrass_y_coord_valuation_height_bounds_5_2, weierstrass_x_coord_valuation_height_bounds_5_2, map_sub, map_div₀, map_mul, map_ofNat, WeierstrassCurve.map_b₂,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
  constructor
  · rintro ⟨hx, hy⟩
    have hP : M.weierstrassP u = τ (L.weierstrassP v) := by linear_combination hx
    exact ⟨hP, by linear_combination 2 * hy + τ W.a₁ * hP⟩
  · rintro ⟨hP, hD⟩
    rw [hP, hD]
    exact ⟨rfl, rfl⟩

private lemma mapped_point_not_in_lattice_gives_wp_deriv (hF : weierstrass_p_surjectivity_and_fiber_structure) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : period_pair_matches_invariants W L)
    (hM : period_pair_matches_invariants (W.map τ) M) {u v : ℂ} (fatou_component : v ∉ L.lattice)
    (h : shift_vector (W.map τ) M u = affine_point_map_field_hom τ (shift_vector W L v)) :
    u ∉ M.lattice ∧ M.weierstrassP u = τ (L.weierstrassP v) ∧
      M.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  obtain ⟨h₁, e₁⟩ := nonzero_image_off_lattice hF hL fatou_component
  rw [e₁] at h
  simp only [affine_point_map_field_hom] at h
  have hu : u ∉ M.lattice := fun hu ↦ by
    rw [(kernel_equals_lattice hF hM u).2 hu] at h
    exact Point.some_ne_zero _ h.symm
  obtain ⟨h₂, e₂⟩ := nonzero_image_off_lattice hF hM hu
  rw [e₂, Point.some.injEq] at h
  exact ⟨hu, (wp_deriv_equiv_under_map τ W L M u v).1 h⟩

private lemma wp_deriv_implies_mapped_point_eq (hF : weierstrass_p_surjectivity_and_fiber_structure) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : period_pair_matches_invariants W L)
    (hM : period_pair_matches_invariants (W.map τ) M) {u v : ℂ} (hu : u ∉ M.lattice) (fatou_component : v ∉ L.lattice)
    (hP : M.weierstrassP u = τ (L.weierstrassP v))
    (hD : M.derivWeierstrassP u = τ (L.derivWeierstrassP v)) :
    shift_vector (W.map τ) M u = affine_point_map_field_hom τ (shift_vector W L v) := by
  obtain ⟨h₁, e₁⟩ := nonzero_image_off_lattice hF hL fatou_component
  obtain ⟨h₂, e₂⟩ := nonzero_image_off_lattice hF hM hu
  rw [e₁, e₂]
  simp only [affine_point_map_field_hom, Point.some.injEq]
  exact (wp_deriv_equiv_under_map τ W L M u v).2 ⟨hP, hD⟩

theorem tau_commutes_with_isogeny_on_points (hF : weierstrass_p_surjectivity_and_fiber_structure) (τ : ℂ ≃+* ℂ)
    {W₁ W₂ W₁' W₂' : WeierstrassCurve ℂ} (h₁ : W₁.map (τ : ℂ →+* ℂ) = W₁')
    (h₂ : W₂.map (τ : ℂ →+* ℂ) = W₂') {L₁ L₂ M₁ M₂ : PeriodPair} (hL₁ : period_pair_matches_invariants W₁ L₁)
    (hL₂ : period_pair_matches_invariants W₂ L₂) (hM₁ : period_pair_matches_invariants W₁' M₁) (hM₂ : period_pair_matches_invariants W₂' M₂)
    {β : ℂ} (beta_ne_zero_2 : β ≠ 0) (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) :
    (∀ ω ∈ M₁.lattice, τ β * ω ∈ M₂.lattice) ∧
      ∀ (Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point) (ker_cod_restrict : W₁'.toAffine.Point →+ W₂'.toAffine.Point),
        (∀ z, Ψ (shift_vector W₁ L₁ z) = shift_vector W₂ L₂ (β * z)) →
        (∀ z, ker_cod_restrict (shift_vector W₁' M₁ z) = shift_vector W₂' M₂ (τ β * z)) →
        ∀ P, point_map_of_curve_eq (τ : ℂ →+* ℂ) h₂ (Ψ P) = ker_cod_restrict (point_map_of_curve_eq (τ : ℂ →+* ℂ) h₁ P) := by
  subst h₁ h₂
  obtain ⟨L', hL', -⟩ := period_pair_scaling_existence L₂ beta_ne_zero_2
  obtain ⟨s, hs⟩ := lattice_inclusion_finite_decomp (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', h_lattice_ext, hs'', e, he⟩ :=
    exists_compatible_mapped_periodPair hF τ hL₁ hL₂ hM₁ hM₂ beta_ne_zero_2 hL' hs
  refine ⟨fun ω hω ↦ (h_lattice_ext ω).mp (hs''.1 hω), fun Ψ ker_cod_restrict hΨ injectivity_proof P ↦ ?_⟩
  change affine_point_map_field_hom (τ : ℂ →+* ℂ) (Ψ P) = ker_cod_restrict (affine_point_map_field_hom (τ : ℂ →+* ℂ) P)
  have h_tau_fixed_2 : τ β ≠ 0 := (map_ne_zero τ).2 beta_ne_zero_2
  have h0 : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, period_pair_matches_invariants W L →
      ∀ w ∈ L.lattice, shift_vector W L w = 0 := fun hL w hw ↦
    (kernel_equals_lattice hF hL w).2 hw
  have hsub : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, period_pair_matches_invariants W L → ∀ z w,
      shift_vector W L (z - w) = shift_vector W L z - shift_vector W L w := fun hL z w ↦
    map_sub (add_monoid_hom_to_points hF hL) z w
  have prod_nonneg_2 : ∀ {W : WeierstrassCurve ℂ},
      affine_point_map_field_hom (τ : ℂ →+* ℂ) (0 : W.toAffine.Point) = 0 := fun {_} ↦ rfl
  have height_invariance_under_field_embedding : ∀ P Q : W₁.toAffine.Point, affine_point_map_field_hom (τ : ℂ →+* ℂ) (P - Q) =
      affine_point_map_field_hom (τ : ℂ →+* ℂ) P - affine_point_map_field_hom (τ : ℂ →+* ℂ) Q :=
    map_sub (affine_point_add_equiv (τ : ℂ →+* ℂ))
  have hinj := map_injective_valuation_height_bounds_5 (τ : ℂ →+* ℂ) (W := W₁)
  obtain ⟨z, rfl⟩ := surjective_affine_map hF hL₁ P
  obtain ⟨z', hdet_eq⟩ := surjective_affine_map hF hM₁
    (affine_point_map_field_hom (τ : ℂ →+* ℂ) (shift_vector W₁ L₁ z))
  rw [← hdet_eq, hΨ, injectivity_proof]
  have h_support_subset_2 : ∀ t : s, shift_vector (W₁.map (τ : ℂ →+* ℂ)) M₁ (z' - e t) =
      affine_point_map_field_hom (τ : ℂ →+* ℂ) (shift_vector W₁ L₁ (z - t)) := fun t ↦ by
    rw [hsub hM₁, hsub hL₁, height_invariance_under_field_embedding, hdet_eq, (he t).2]
  have existence_of_differentiable_determinant_function : z ∈ L'.lattice ↔ z' ∈ L''.lattice := by
    constructor
    · intro hz
      rcases hs.2.2.2 z hz with coordinate_satisfies_H | ⟨t, ht, hzt⟩
      · have h1 : shift_vector (W₁.map (τ : ℂ →+* ℂ)) M₁ z' = 0 := by
          rw [hdet_eq, h0 hL₁ z coordinate_satisfies_H, prod_nonneg_2]
        exact hs''.1 ((kernel_equals_lattice hF hM₁ z').1 h1)
      · have h1 : shift_vector (W₁.map (τ : ℂ →+* ℂ)) M₁ (z' - e ⟨t, ht⟩) = 0 := by
          rw [h_support_subset_2, h0 hL₁ _ hzt, prod_nonneg_2]
        have h2 := hs''.1 ((kernel_equals_lattice hF hM₁ _).1 h1)
        simpa using add_mem h2 (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    · intro hz
      rcases hs''.2.2.2 z' hz with coordinate_satisfies_H | ⟨t'', ht'', hzt⟩
      · have h1 : shift_vector W₁ L₁ z = 0 := hinj (by rw [← hdet_eq, h0 hM₁ _ coordinate_satisfies_H, prod_nonneg_2])
        exact hs.1 ((kernel_equals_lattice hF hL₁ z).1 h1)
      · obtain ⟨t, ht⟩ : ∃ t : s, e t = ⟨t'', ht''⟩ := e.surjective _
        have h1 : shift_vector W₁ L₁ (z - t) = 0 := by
          apply hinj
          rw [← h_support_subset_2, ht, prod_nonneg_2]
          exact h0 hM₁ _ hzt
        have h2 := hs.1 ((kernel_equals_lattice hF hL₁ _).1 h1)
        simpa using add_mem h2 (hs.2.1 _ t.2).1
  by_cases hz : z ∈ L'.lattice
  · rw [h0 hL₂ _ ((hL' z).1 hz), h0 hM₂ _ ((h_lattice_ext z').1 (existence_of_differentiable_determinant_function.1 hz)), prod_nonneg_2]
  have coordinate_satisfies_H : z ∉ L₁.lattice := fun h ↦ hz (hs.1 h)
  have hzt : ∀ t : s, z - t ∉ L₁.lattice := fun t h ↦
    hz (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1)
  obtain ⟨-, hP0, hD0⟩ := mapped_point_not_in_lattice_gives_wp_deriv hF _ hL₁ hM₁ coordinate_satisfies_H hdet_eq
  have h_bound_42 : ∀ t : s, M₁.weierstrassP (z' - e t) = τ (L₁.weierstrassP (z - t)) := fun t ↦
    (mapped_point_not_in_lattice_gives_wp_deriv hF _ hL₁ hM₁ (hzt t) (h_support_subset_2 t)).2.1
  have h_diff_det : ∀ t : s, M₁.derivWeierstrassP (z' - e t) = τ (L₁.derivWeierstrassP (z - t)) :=
    fun t ↦ (mapped_point_not_in_lattice_gives_wp_deriv hF _ hL₁ hM₁ (hzt t) (h_support_subset_2 t)).2.2
  have hPe : ∀ t : s, M₁.weierstrassP (e t) = τ (L₁.weierstrassP t) := fun t ↦ (he t).1
  obtain ⟨A₁, A₂⟩ := weierstrass_p_scaled_by_lattice_isogeny beta_ne_zero_2 hL' hs z
  obtain ⟨B₁, B₂⟩ := weierstrass_p_scaled_by_lattice_isogeny h_tau_fixed_2 h_lattice_ext hs'' z'
  refine (wp_deriv_implies_mapped_point_eq hF _ hL₂ hM₂ (fun h ↦ existence_of_differentiable_determinant_function.not.mp hz
    ((h_lattice_ext z').2 h)) (fun h ↦ hz ((hL' z).2 h)) ?_ ?_).symm
  · rw [B₁, A₁, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [RingHom.coe_coe, map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, hP0, h_bound_42,
      hPe]
  · rw [B₂, A₂, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [RingHom.coe_coe, map_mul, map_pow, map_inv₀, map_add, map_sum, hD0, h_diff_det]

end valuation_height_bounds_4.entropy_structure
