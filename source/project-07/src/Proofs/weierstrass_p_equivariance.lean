module
public import Proofs.period_pair_invariants
public import Proofs.weierstrass_p_lattice
public import Proofs.weierstrass_lattice_hom
public import Proofs.lattice_torsion_decomp

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve WeierstrassCurve.Affine

private lemma weierstrass_p_additive (hF : weierstrass_p_surjectivity_and_fiber_structure) {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : period_pair_matches_invariants W L) (z w : ℂ) :
    weierstrass_point_map W L (z - w) = weierstrass_point_map W L z - weierstrass_point_map W L w :=
  map_sub (add_monoid_hom_to_points hF hL) z w

private lemma ring_equiv_weierstrass_data_iff (τ : ℂ ≃+* ℂ) {W : WeierstrassCurve ℂ}
    (hτ : W.map (τ : ℂ →+* ℂ) = W) (L : PeriodPair) (u v : ℂ) :
    weierstrass_x_coord_valuation_height_bounds_5_2 W L u = τ (weierstrass_x_coord_valuation_height_bounds_5_2 W L v) ∧ weierstrass_y_coord_valuation_height_bounds_5_2 W L u = τ (weierstrass_y_coord_valuation_height_bounds_5_2 W L v) ↔
      L.weierstrassP u = τ (L.weierstrassP v) ∧
        L.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  have hb₂ : τ W.b₂ = W.b₂ := by
    have h := congrArg WeierstrassCurve.b₂ hτ
    rwa [WeierstrassCurve.map_b₂] at h
  have ha₁ : τ W.a₁ = W.a₁ := congrArg WeierstrassCurve.a₁ hτ
  have ha₃ : τ W.a₃ = W.a₃ := congrArg WeierstrassCurve.a₃ hτ
  simp only [weierstrass_y_coord_valuation_height_bounds_5_2, weierstrass_x_coord_valuation_height_bounds_5_2, map_sub, map_div₀, map_mul, map_ofNat, hb₂, ha₁, ha₃]
  constructor
  · rintro ⟨hx, hy⟩
    have hP : L.weierstrassP u = τ (L.weierstrassP v) := by linear_combination hx
    exact ⟨hP, by linear_combination 2 * hy + W.a₁ * hP⟩
  · rintro ⟨hP, hD⟩
    rw [hP, hD]
    exact ⟨rfl, rfl⟩

private lemma ring_equiv_weierstrass_p_transfer (hF : weierstrass_p_surjectivity_and_fiber_structure) (τ : ℂ ≃+* ℂ)
    {W : WeierstrassCurve ℂ} (hτ : W.map (τ : ℂ →+* ℂ) = W) {L : PeriodPair}
    (hL : period_pair_matches_invariants W L) {u v : ℂ} (boolean_component_weight : v ∉ L.lattice)
    (h : weierstrass_point_map W L u = point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ (weierstrass_point_map W L v)) :
    u ∉ L.lattice ∧ L.weierstrassP u = τ (L.weierstrassP v) ∧
      L.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  obtain ⟨h₁, e₁⟩ := nonzero_image_off_lattice hF hL boolean_component_weight
  obtain ⟨h₁', e₁'⟩ := nonsingular_preserved_under_curve_map (τ : ℂ →+* ℂ) hτ h₁
  rw [e₁, e₁'] at h
  have hu : u ∉ L.lattice := fun hu ↦ by
    rw [(kernel_equals_lattice hF hL u).2 hu] at h
    exact Point.some_ne_zero _ h.symm
  obtain ⟨h₂, e₂⟩ := nonzero_image_off_lattice hF hL hu
  rw [e₂, Point.some.injEq] at h
  exact ⟨hu, (ring_equiv_weierstrass_data_iff τ hτ L u v).1 h⟩

private lemma weierstrass_p_equivariant_under_ring_aut (hF : weierstrass_p_surjectivity_and_fiber_structure) (τ : ℂ ≃+* ℂ)
    {W : WeierstrassCurve ℂ} (hτ : W.map (τ : ℂ →+* ℂ) = W) {L : PeriodPair}
    (hL : period_pair_matches_invariants W L) {u v : ℂ} (hu : u ∉ L.lattice) (boolean_component_weight : v ∉ L.lattice)
    (hP : L.weierstrassP u = τ (L.weierstrassP v))
    (hD : L.derivWeierstrassP u = τ (L.derivWeierstrassP v)) :
    weierstrass_point_map W L u = point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ (weierstrass_point_map W L v) := by
  obtain ⟨h₁, e₁⟩ := nonzero_image_off_lattice hF hL boolean_component_weight
  obtain ⟨h₁', e₁'⟩ := nonsingular_preserved_under_curve_map (τ : ℂ →+* ℂ) hτ h₁
  obtain ⟨h₂, e₂⟩ := nonzero_image_off_lattice hF hL hu
  rw [e₁, e₁', e₂, Point.some.injEq]
  exact (ring_equiv_weierstrass_data_iff τ hτ L u v).2 ⟨hP, hD⟩

theorem point_map_commutes_with_tau (hF : weierstrass_p_surjectivity_and_fiber_structure) {W₁ W₂ : WeierstrassCurve ℂ}
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    {L₁ L₂ : PeriodPair} (hL₁ : period_pair_matches_invariants W₁ L₁) (hL₂ : period_pair_matches_invariants W₂ L₂) {β : ℂ}
    (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) {Ψ ker_cod_restrict : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (weierstrass_point_map W₁ L₁ z) = weierstrass_point_map W₂ L₂ (β * z))
    (injectivity_proof : ∀ z, ker_cod_restrict (weierstrass_point_map W₁ L₁ z) = weierstrass_point_map W₂ L₂ (τ β * z))
    (P : W₁.toAffine.Point) :
    point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₂ (Ψ P) = ker_cod_restrict (point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₁ P) := by
  have h0 : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, period_pair_matches_invariants W L →
      ∀ w ∈ L.lattice, weierstrass_point_map W L w = 0 := fun hL w hw ↦
    (kernel_equals_lattice hF hL w).2 hw
  obtain ⟨z, rfl⟩ := surjective_affine_map hF hL₁ P
  obtain ⟨z', hdet_eq⟩ := surjective_affine_map hF hL₁
    (point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₁ (weierstrass_point_map W₁ L₁ z))
  rw [← hdet_eq, hΨ, injectivity_proof]
  rcases eq_or_ne β 0 with rfl | beta_ne_zero
  · rw [map_zero, zero_mul, zero_mul, h0 hL₂ 0 (zero_mem _), map_zero]
  obtain ⟨L', hL', -⟩ := period_pair_scaling_existence L₂ beta_ne_zero
  obtain ⟨s, hs⟩ := lattice_inclusion_finite_decomp (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', h_lattice_ext, hs'', e, he⟩ := galois_weierstrass_p_transfer τ hF hτ₁ hτ₂ hL₁ hL₂ beta_ne_zero hL' hs
  have hinj := point_map_injective_valuation_height_bounds_5_3 (τ : ℂ →+* ℂ) hτ₁
  have hsub : ∀ t : s, weierstrass_point_map W₁ L₁ (z' - e t) =
      point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ₁ (weierstrass_point_map W₁ L₁ (z - t)) := fun t ↦ by
    rw [weierstrass_p_additive hF hL₁, weierstrass_p_additive hF hL₁, map_sub, hdet_eq, he]
  have existence_of_differentiable_determinant_function : z ∈ L'.lattice ↔ z' ∈ L''.lattice := by
    constructor
    · intro hz
      rcases hs.2.2.2 z hz with coordinate_satisfies_H | ⟨t, ht, hzt⟩
      · have h1 : weierstrass_point_map W₁ L₁ z' = 0 := by rw [hdet_eq, h0 hL₁ z coordinate_satisfies_H, map_zero]
        exact hs''.1 ((kernel_equals_lattice hF             hL₁ z').1 h1)
      · have h1 : weierstrass_point_map W₁ L₁ (z' - e ⟨t, ht⟩) = 0 := by
          rw [hsub, h0 hL₁ _ hzt, map_zero]
        have h2 := hs''.1 ((kernel_equals_lattice hF hL₁ _).1 h1)
        simpa using add_mem h2 (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    · intro hz
      rcases hs''.2.2.2 z' hz with coordinate_satisfies_H | ⟨t'', ht'', hzt⟩
      · have h1 : weierstrass_point_map W₁ L₁ z = 0 := hinj (by rw [← hdet_eq, h0 hL₁ _ coordinate_satisfies_H, map_zero])
        exact hs.1 ((kernel_equals_lattice hF hL₁ z).1 h1)
      · obtain ⟨t, ht⟩ : ∃ t : s, e t = ⟨t'', ht''⟩ := e.surjective _
        have h1 : weierstrass_point_map W₁ L₁ (z - t) = 0 := by
          apply hinj
          rw [← hsub, map_zero, ht]
          exact h0 hL₁ _ hzt
        have h2 := hs.1 ((kernel_equals_lattice hF hL₁ _).1 h1)
        simpa using add_mem h2 (hs.2.1 _ t.2).1
  by_cases hz : z ∈ L'.lattice
  · rw [h0 hL₂ _ ((hL' z).1 hz), h0 hL₂ _ ((h_lattice_ext z').1 (existence_of_differentiable_determinant_function.1 hz)), map_zero]
  have coordinate_satisfies_H : z ∉ L₁.lattice := fun h ↦ hz (hs.1 h)
  have hzt : ∀ t : s, z - t ∉ L₁.lattice := fun t h ↦
    hz (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1)
  obtain ⟨-, hP0, hD0⟩ := ring_equiv_weierstrass_p_transfer hF τ hτ₁ hL₁ coordinate_satisfies_H hdet_eq
  have h_bound_32 : ∀ t : s, L₁.weierstrassP (z' - e t) = τ (L₁.weierstrassP (z - t)) := fun t ↦
    (ring_equiv_weierstrass_p_transfer hF τ hτ₁ hL₁ (hzt t) (hsub t)).2.1
  have h_diff_det_2 : ∀ t : s, L₁.derivWeierstrassP (z' - e t) = τ (L₁.derivWeierstrassP (z - t)) :=
    fun t ↦ (ring_equiv_weierstrass_p_transfer hF τ hτ₁ hL₁ (hzt t) (hsub t)).2.2
  have hPe : ∀ t : s, L₁.weierstrassP (e t) = τ (L₁.weierstrassP t) := fun t ↦
    (ring_equiv_weierstrass_p_transfer hF τ hτ₁ hL₁ (hs.2.1 _ t.2).2 (he t)).2.1
  obtain ⟨A₁, A₂⟩ := weierstrass_p_scaled_by_lattice_isogeny beta_ne_zero hL' hs z
  obtain ⟨B₁, B₂⟩ := weierstrass_p_scaled_by_lattice_isogeny ((map_ne_zero τ).2 beta_ne_zero) h_lattice_ext hs'' z'
  refine (weierstrass_p_equivariant_under_ring_aut hF τ hτ₂ hL₂ (fun h ↦ existence_of_differentiable_determinant_function.not.mp hz
    ((h_lattice_ext z').2 h)) (fun h ↦ hz ((hL' z).2 h)) ?_ ?_).symm
  · rw [B₁, A₁, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, hP0, h_bound_32, hPe]
  · rw [B₂, A₂, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [map_mul, map_pow, map_inv₀, map_add, map_sum, hD0, h_diff_det_2]

end valuation_height_bounds_4
