module
public import Proofs.weierstrass_p_lattice
public import Proofs.curve_point_map
public import Proofs.weierstrass_lattice_hom
public import Proofs.torsion_algebraicity
public import Proofs.alg_closed_ring_hom_surj
public import Proofs.lattice_torsion_decomp
public import Proofs.intermediate_period_lattice

@[expose] public section

namespace valuation_height_bounds_3

open WeierstrassCurve WeierstrassCurve.Affine

section Range

variable {K : Type} [Field K] (ι : K →+* ℂ) {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ}

open Classical in
private lemma point_in_range_of_embedding (h : W.map ι = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hx : x ∈ ι.fieldRange) (hy : y ∈ ι.fieldRange) :
    Point.some x y hxy ∈ (point_map_of_curve_eq ι h).range := by
  obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.1 hx
  obtain ⟨b, rfl⟩ := RingHom.mem_fieldRange.1 hy
  subst h
  have hab : W.toAffine.Nonsingular a b := (W.toAffine.map_nonsingular ι.injective a b).1 hxy
  obtain ⟨_, e⟩ := nonsingular_preserved_under_curve_map ι rfl hab
  exact ⟨_, e⟩

open Classical in
private lemma range_implies_field_membership (h : W.map ι = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hP : Point.some x y hxy ∈ (point_map_of_curve_eq ι h).range) :
    x ∈ ι.fieldRange ∧ y ∈ ι.fieldRange := by
  obtain ⟨P, hP⟩ := hP
  subst h
  cases P with
  | zero =>
    have h0 : point_map_of_curve_eq ι rfl (0 : W.toAffine.Point) = 0 := map_zero _
    exact (Point.some_ne_zero _ (hP.symm.trans h0)).elim
  | some a b hab =>
    obtain ⟨_, e⟩ := nonsingular_preserved_under_curve_map ι rfl hab
    obtain ⟨rfl, rfl⟩ := Point.some.inj (e.symm.trans hP)
    exact ⟨RingHom.mem_fieldRange_self ι a, RingHom.mem_fieldRange_self ι b⟩

private lemma coefficients_in_field_range (h : W.map ι = V) :
    V.a₁ ∈ ι.fieldRange ∧ V.a₃ ∈ ι.fieldRange ∧ V.b₂ ∈ ι.fieldRange := by
  subst h
  exact ⟨RingHom.mem_fieldRange_self ι _, RingHom.mem_fieldRange_self ι _,
    (map_b₂ W ι).symm ▸ RingHom.mem_fieldRange_self ι _⟩

private lemma weierstrass_values_in_field_range (h : W.map ι = V) {L : PeriodPair} {w : ℂ}
    (hp : L.weierstrassP w ∈ ι.fieldRange) (hd : L.derivWeierstrassP w ∈ ι.fieldRange) :
    weierstrass_x_coord_valuation_height_bounds_5_2 V L w ∈ ι.fieldRange ∧ weierstrass_y_coord_valuation_height_bounds_5_2 V L w ∈ ι.fieldRange := by
  obtain ⟨h₁, h₃, h₂⟩ := coefficients_in_field_range ι h
  have hX : weierstrass_x_coord_valuation_height_bounds_5_2 V L w ∈ ι.fieldRange := sub_mem hp (div_mem h₂ (ofNat_mem _ 12))
  exact ⟨hX, div_mem (sub_mem (sub_mem hd (mul_mem h₁ hX)) h₃) (ofNat_mem _ 2)⟩

open Classical in
private lemma weierstrass_p_and_deriv_in_field_range (hF : weierstrass_p_surjectivity_and_fiber_structure) (h : W.map ι = V)
    {L : PeriodPair} (hL : period_pair_matches_invariants V L) {w : ℂ} (hw : w ∉ L.lattice)
    (hP : weierstrass_point_map V L w ∈ (point_map_of_curve_eq ι h).range) :
    L.weierstrassP w ∈ ι.fieldRange ∧ L.derivWeierstrassP w ∈ ι.fieldRange := by
  obtain ⟨hns, e⟩ := nonzero_image_off_lattice hF hL hw
  rw [e] at hP
  obtain ⟨hx, hy⟩ := range_implies_field_membership ι h hns hP
  obtain ⟨h₁, h₃, h₂⟩ := coefficients_in_field_range ι h
  have nonvanishing_product_lambda_action_and_filtration : L.weierstrassP w = weierstrass_x_coord_valuation_height_bounds_5_2 V L w + V.b₂ / 12 := by
    rw [weierstrass_x_coord_valuation_height_bounds_5_2, sub_add_cancel]
  have scaled_product_param : L.derivWeierstrassP w = 2 * weierstrass_y_coord_valuation_height_bounds_5_2 V L w + V.a₁ * weierstrass_x_coord_valuation_height_bounds_5_2 V L w + V.a₃ := by
    rw [weierstrass_y_coord_valuation_height_bounds_5_2]
    ring
  refine ⟨nonvanishing_product_lambda_action_and_filtration ▸ add_mem hx (div_mem h₂ (ofNat_mem _ 12)), scaled_product_param ▸ ?_⟩
  exact add_mem (add_mem (mul_mem (ofNat_mem _ 2) hy) (mul_mem h₁ hx)) h₃

end Range

open Classical in
private lemma weierstrass_point_in_field_range (hU : existence_of_period_pair_valuation_height_bounds_5_2) (hF : weierstrass_p_surjectivity_and_fiber_structure)
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    {L : PeriodPair} (hL : period_pair_matches_invariants (W.map σ) L) {n : ℕ} (hn : 0 < n) {t : ℂ}
    (ht : (n : ℂ) * t ∈ L.lattice) : weierstrass_point_map _ L t ∈ (point_map_of_curve_eq ι h).range := by
  by_cases h_intro_24 : t ∈ L.lattice
  · rw [(kernel_equals_lattice hF hL t).2 h_intro_24]
    exact zero_mem _
  obtain ⟨hns, e⟩ := nonzero_image_off_lattice hF hL h_intro_24
  rw [← nsmul_eq_mul] at ht
  have h_remaining_assumption : n • weierstrass_point_map (W.map σ) L t = 0 :=
    (map_nsmul (add_monoid_hom_to_points hF hL) n t).symm.trans
      ((kernel_equals_lattice hF hL _).2 ht)
  rw [e] at h_remaining_assumption ⊢
  obtain ⟨hx, hy⟩ := torsion_points_are_algebraic_over_Q hU hF W σ hΔ hn hns h_remaining_assumption
  obtain ⟨a, ha⟩ := RingHom.mem_range.1 (alg_closed_ring_hom_surjective_on_algebraic ι hx)
  obtain ⟨b, hb⟩ := RingHom.mem_range.1 (alg_closed_ring_hom_surjective_on_algebraic ι hy)
  exact point_in_range_of_embedding ι h hns (ha ▸ RingHom.mem_fieldRange_self ι a)
    (hb ▸ RingHom.mem_fieldRange_self ι b)

open Classical in
theorem group_hom_preserves_field_range (hU : existence_of_period_pair_valuation_height_bounds_5_2) (hF : weierstrass_p_surjectivity_and_fiber_structure) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0)
    (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (h₁ : (W₁.baseChange (AlgebraicClosure F)).map ι = W₁.map σ)
    (h₂ : (W₂.baseChange (AlgebraicClosure F)).map ι = W₂.map σ) {L₁ L₂ : PeriodPair}
    (hL₁ : period_pair_matches_invariants (W₁.map σ) L₁) (hL₂ : period_pair_matches_invariants (W₂.map σ) L₂) {β : ℂ}
    (hβ : IsAlgebraic ℚ β) (hmul : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice)
    {Ψ : (W₁.map σ).toAffine.Point →+ (W₂.map σ).toAffine.Point}
    (hΨ : ∀ z, Ψ (weierstrass_point_map _ L₁ z) = weierstrass_point_map _ L₂ (β * z)) (P : weierstrass_points_algebraic_closure W₁) :
    Ψ (point_map_of_curve_eq ι h₁ P) ∈ (point_map_of_curve_eq ι h₂).range := by
  obtain ⟨z, hz⟩ := surjective_affine_map hF hL₁ (point_map_of_curve_eq ι h₁ P)
  rw [← hz, hΨ]
  by_cases h_witness_23 : β * z ∈ L₂.lattice
  · rw [(kernel_equals_lattice hF hL₂ _).2 h_witness_23]
    exact zero_mem _
  have beta_ne_zero : β ≠ 0 := by
    rintro rfl
    exact h_witness_23 (by simp)
  obtain ⟨L', hL', -, -, -⟩ := period_pair_scaling_existence L₂ beta_ne_zero
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω ↦ (hL' ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := lattice_inclusion_finite_decomp hle
  obtain ⟨n, hn, norm_mul_2⟩ := lattice_containment_index_valuation_height_bounds_5 hle
  have h_lattice_mem_2 : z ∉ L'.lattice := fun h ↦ h_witness_23 ((hL' z).1 h)
  obtain ⟨nonvanishing_product_lambda_action_and_filtration, scaled_product_param⟩ := weierstrass_p_scaled_by_lattice_isogeny beta_ne_zero hL' hs z
  have hPz : weierstrass_point_map _ L₁ z ∈ (point_map_of_curve_eq ι h₁).range := hz ▸ ⟨P, rfl⟩
  have h_bound_34 : ∀ t ∈ s, weierstrass_point_map _ L₁ t ∈ (point_map_of_curve_eq ι h₁).range := fun t ht ↦
    weierstrass_point_in_field_range hU hF W₁ hΔ₁ σ ι h₁ hL₁ hn (norm_mul_2 t (hs.2.1 t ht).1)
  have h_proj_in_range : ∀ t ∈ s, weierstrass_point_map _ L₁ (z - t) ∈ (point_map_of_curve_eq ι h₁).range := by
    intro t ht
    have e := additivity_main_theorem hF hL₁ (z - t) t
    rw [sub_add_cancel] at e
    rw [eq_sub_of_add_eq e.symm]
    exact sub_mem hPz (h_bound_34 t ht)
  have hz₁ : z ∉ L₁.lattice := fun h ↦ h_lattice_mem_2 (hle h)
  have hzt : ∀ t ∈ s, z - t ∉ L₁.lattice := fun t ht h ↦
    h_lattice_mem_2 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
  have hR := fun w hw hP ↦ weierstrass_p_and_deriv_in_field_range ι hF h₁ hL₁ (w := w) hw hP
  have beta_norm_bound : β ∈ ι.fieldRange := by
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 (alg_closed_ring_hom_surjective_on_algebraic ι hβ)
    exact hb ▸ RingHom.mem_fieldRange_self ι b
  have hp : L₂.weierstrassP (β * z) ∈ ι.fieldRange := by
    rw [nonvanishing_product_lambda_action_and_filtration]
    refine mul_mem (pow_mem (inv_mem beta_norm_bound) 2) (add_mem (hR z hz₁ hPz).1 (sum_mem fun t ht ↦ ?_))
    exact sub_mem (hR _ (hzt t ht) (h_proj_in_range t ht)).1 (hR t (hs.2.1 t ht).2 (h_bound_34 t ht)).1
  have hd : L₂.derivWeierstrassP (β * z) ∈ ι.fieldRange := by
    rw [scaled_product_param]
    refine mul_mem (pow_mem (inv_mem beta_norm_bound) 3) (add_mem (hR z hz₁ hPz).2 (sum_mem fun t ht ↦ ?_))
    exact (hR _ (hzt t ht) (h_proj_in_range t ht)).2
  obtain ⟨hns, e⟩ := nonzero_image_off_lattice hF hL₂ h_witness_23
  obtain ⟨hX, hY⟩ := weierstrass_values_in_field_range ι h₂ hp hd
  rw [e]
  exact point_in_range_of_embedding ι h₂ hns hX hY

end valuation_height_bounds_3
