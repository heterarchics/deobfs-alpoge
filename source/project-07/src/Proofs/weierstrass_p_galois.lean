module
public import Proofs.weierstrass_p_equivariance
public import Proofs.weierstrass_field_range
public import Proofs.alg_closed_field_iso
public import Proofs.tangent_line_polynomial
public import Proofs.weierstrass_algebraicity

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve WeierstrassCurve.Affine

private lemma add_group_factor_through_injective {A B C : Type} [AddGroup A] [AddGroup B] [AddGroup C]
    (f : A →+ C) (g : B →+ C) (hg : Function.Injective g) (h : ∀ a, f a ∈ g.range) :
    ∃ φ : A →+ B, ∀ a, g (φ a) = f a := by
  choose φ hφ using fun a ↦ AddMonoidHom.mem_range.1 (h a)
  refine ⟨{ toFun := φ, map_zero' := hg ?_, map_add' := fun a b ↦ hg ?_ }, hφ⟩
  · rw [hφ, map_zero, map_zero]
  · rw [hφ, map_add f, map_add g, hφ, hφ]

open Classical in
private lemma surjectivity_of_point_lifting {K : Type} [Field K] (f : K →+* ℂ)
    {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ} (h : W.map f = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hx : x ∈ f.range) (hy : y ∈ f.range) :
    ∃ T, point_map_of_curve_eq f h T = .some x y hxy := by
  obtain ⟨a, rfl⟩ := RingHom.mem_range.1 hx
  obtain ⟨b, rfl⟩ := RingHom.mem_range.1 hy
  subst h
  obtain ⟨_, e⟩ := nonsingular_preserved_under_curve_map f rfl ((W.toAffine.map_nonsingular f.injective a b).1 hxy)
  exact ⟨_, e⟩

open Classical in
private lemma weierstrass_xp_commutes_with_embedding {K : Type} [Field K] (f : K →+* ℂ)
    {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ} (h : W.map f = V)
    (hF : weierstrass_p_surjectivity_and_fiber_structure) {L : PeriodPair} (hL : period_pair_matches_invariants V L) {Q : W.toAffine.Point}
    {w : ℂ} (hw : w ∉ L.lattice) (hQ : point_map_of_curve_eq f h Q = weierstrass_point_map V L w) :
    f (affine_point_to_element Q) = weierstrass_x_coord_valuation_height_bounds_5_2 V L w := by
  obtain ⟨hns, e⟩ := nonzero_image_off_lattice hF hL hw
  rw [e] at hQ
  cases Q with
  | zero =>
    have h0 : point_map_of_curve_eq f h (0 : W.toAffine.Point) = 0 := map_zero _
    exact (Point.some_ne_zero _ (hQ.symm.trans h0)).elim
  | some x y hxy =>
    obtain ⟨_, e'⟩ := nonsingular_preserved_under_curve_map f h hxy
    exact (Point.some.inj (e'.symm.trans hQ)).1

open Classical in
private lemma torsion_point_lift_via_algebraic_closure (hU : existence_of_period_pair_valuation_height_bounds_5_2) (hF : weierstrass_p_surjectivity_and_fiber_structure)
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    {L : PeriodPair} (hL : period_pair_matches_invariants (W.map σ) L) {n : ℕ} (hn : 0 < n) {t : ℂ}
    (ht : (n : ℂ) * t ∈ L.lattice) : ∃ T, point_map_of_curve_eq ι h T = weierstrass_point_map _ L t := by
  by_cases h_intro_25 : t ∈ L.lattice
  · exact ⟨0, (map_zero _).trans ((kernel_equals_lattice hF hL t).2 h_intro_25).symm⟩
  obtain ⟨hns, e⟩ := nonzero_image_off_lattice hF hL h_intro_25
  rw [← nsmul_eq_mul] at ht
  have h_remaining_assumption : n • weierstrass_point_map (W.map σ) L t = 0 :=
    (map_nsmul (add_monoid_hom_to_points hF hL) n t).symm.trans ((kernel_equals_lattice hF hL _).2 ht)
  rw [e] at h_remaining_assumption ⊢
  obtain ⟨hx, hy⟩ := torsion_points_are_algebraic_over_Q hU hF W σ hΔ hn hns h_remaining_assumption
  exact surjectivity_of_point_lifting ι h hns (alg_closed_ring_hom_surjective_on_algebraic ι hx)
    (alg_closed_ring_hom_surjective_on_algebraic ι hy)

open Classical in
private lemma weierstrass_p_galois_equivariance {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ) (τ : ℂ ≃+* ℂ)
    (hτ : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ) (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hg : ∀ x, τ (ι x) = ι (g x)) (P : weierstrass_points_algebraic_closure W) :
    point_map_of_curve_eq ι h (galois_action_on_weierstrass_points W g P) = point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ (point_map_of_curve_eq ι h P) := by
  cases P with
  | zero =>
    change point_map_of_curve_eq ι h (galois_action_on_weierstrass_points W g 0) = point_map_of_curve_eq (τ : ℂ →+* ℂ) hτ (point_map_of_curve_eq ι h 0)
    simp only [map_zero]
  | some x y hxy =>
    obtain ⟨hQ, ring_of_integers_equiv_primitive_recursive_computability⟩ : ∃ hQ, galois_action_on_weierstrass_points W g (.some x y hxy) = .some (g x) (g y) hQ :=
      ⟨_, Point.map_some _ hxy⟩
    obtain ⟨h₁, e₁⟩ := nonsingular_preserved_under_curve_map ι h hxy
    obtain ⟨h₂, e₂⟩ := nonsingular_preserved_under_curve_map (τ : ℂ →+* ℂ) hτ h₁
    obtain ⟨h₃, e₃⟩ := nonsingular_preserved_under_curve_map ι h hQ
    rw [ring_of_integers_equiv_primitive_recursive_computability, e₁, e₂, e₃]
    simp only [RingEquiv.coe_toRingHom, hg]

open Classical in
theorem isogeny_formula_weierstrass_p (hU : existence_of_period_pair_valuation_height_bounds_5_2) (hF : weierstrass_p_surjectivity_and_fiber_structure) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0)
    (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} (hL₁ : period_pair_matches_invariants (W₁.map σ) L₁)
    (hL₂ : period_pair_matches_invariants (W₂.map σ) L₂) {α : F} (hα : α ≠ 0)
    (hmul : ∀ ω ∈ L₁.lattice, σ α * ω ∈ L₂.lattice) :
    ∃ (φ : weierstrass_points_algebraic_closure W₁ →+ weierstrass_points_algebraic_closure W₂) (S : Finset (weierstrass_points_algebraic_closure W₁)),
      (∀ T, T ∈ S ↔ T ≠ 0 ∧ φ T = 0) ∧
      (∀ g P, φ (galois_action_on_weierstrass_points W₁ g P) = galois_action_on_weierstrass_points W₂ g (φ P)) ∧
      ∀ P, φ P ≠ 0 → (∀ T ∈ S, affine_point_to_element P ≠ affine_point_to_element T) ∧
        affine_point_to_element (φ P) = (algebraMap F (AlgebraicClosure F) α)⁻¹ ^ 2 *
          (affine_point_to_element P + algebraMap F (AlgebraicClosure F) W₁.b₂ / 12 +
            ∑ T ∈ S, (affine_point_to_element (P + T) - affine_point_to_element T)) -
          algebraMap F (AlgebraicClosure F) W₂.b₂ / 12 := by
  obtain ⟨ι, hι⟩ : ∃ ι : AlgebraicClosure F →+* ℂ, ι.comp (algebraMap F _) = σ := by
    let : Algebra F ℂ := σ.toAlgebra
    exact ⟨_, (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).comp_algebraMap⟩
  have h_partition_2 : ∀ a, ι (algebraMap F _ a) = σ a := fun a ↦ RingHom.congr_fun hι a
  have hW : ∀ W : WeierstrassCurve F, (W.baseChange (AlgebraicClosure F)).map ι = W.map σ :=
    fun W ↦ by rw [WeierstrassCurve.baseChange, map_map, hι]
  have h₁ := hW W₁
  have h₂ := hW W₂
  have gaussian_embedding_property := point_map_injective_valuation_height_bounds_5_3 ι h₁
  have h_gauss_emb := point_map_injective_valuation_height_bounds_5_3 ι h₂
  obtain ⟨Ψ, hΨ⟩ := weierstrass_lattice_hom_induced_by_scalar hF hL₁ hL₂ hmul
  have hβ : IsAlgebraic ℚ (σ α) := (Algebra.IsAlgebraic.isAlgebraic α).algHom σ.toRatAlgHom
  obtain ⟨φ, hφ⟩ := add_group_factor_through_injective (Ψ.comp (point_map_of_curve_eq ι h₁)) (point_map_of_curve_eq ι h₂) h_gauss_emb
    (group_hom_preserves_field_range hU hF W₁ W₂ hΔ₁ σ ι h₁ h₂ hL₁ hL₂ hβ hmul hΨ)
  simp only [AddMonoidHom.comp_apply] at hφ
  have beta_ne_zero : σ α ≠ 0 := (map_ne_zero σ).2 hα
  obtain ⟨L', hL', -, -, -⟩ := period_pair_scaling_existence L₂ beta_ne_zero
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω ↦ (hL' ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := lattice_inclusion_finite_decomp hle
  obtain ⟨n, hn, norm_mul_2⟩ := lattice_containment_index_valuation_height_bounds_5 hle
  have existence_of_differentiable_determinant_function : ∀ P z, point_map_of_curve_eq ι h₁ P = weierstrass_point_map _ L₁ z → (φ P = 0 ↔ z ∈ L'.lattice) := by
    intro P z hz
    rw [← map_eq_zero_iff _ h_gauss_emb, hφ, hz, hΨ, kernel_equals_lattice hF hL₂, hL']
  have jacobian_eq : ∀ z t, z - t ∈ L₁.lattice →
      weierstrass_point_map (W₁.map σ) L₁ z = weierstrass_point_map _ L₁ t := by
    intro z t h
    have e := additivity_main_theorem hF hL₁ (z - t) t
    rwa [sub_add_cancel, (kernel_equals_lattice hF hL₁ _).2 h, zero_add] at e
  have : Nonempty (weierstrass_points_algebraic_closure W₁) := ⟨0⟩
  choose! T hT using fun t (ht : t ∈ s) ↦
    torsion_point_lift_via_algebraic_closure hU hF W₁ hΔ₁ σ ι h₁ hL₁ hn (norm_mul_2 t (hs.2.1 t ht).1)
  have injective_t : Set.InjOn T s := by
    intro t ht t' ht' e
    apply hs.2.2.1 t ht t' ht'
    have e₂ : weierstrass_point_map (W₁.map σ) L₁ t = weierstrass_point_map _ L₁ t' := by
      rw [← hT t ht, ← hT t' ht', e]
    rw [← kernel_equals_lattice hF hL₁]
    have e₃ := additivity_main_theorem hF hL₁ (t - t') t'
    rw [sub_add_cancel, e₂] at e₃
    exact add_right_cancel (e₃.symm.trans (zero_add _).symm)
  have hS : ∀ Q, Q ∈ s.image T ↔ Q ≠ 0 ∧ φ Q = 0 := by
    intro Q
    constructor
    · intro hQ
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ
      refine ⟨fun h0 ↦ (hs.2.1 t ht).2 ?_, (existence_of_differentiable_determinant_function _ t (hT t ht)).2 (hs.2.1 t ht).1⟩
      rw [← kernel_equals_lattice hF hL₁, ← hT t ht, h0, map_zero]
    · rintro ⟨h0, phi_bound⟩
      obtain ⟨z, hz⟩ := surjective_affine_map hF hL₁ (point_map_of_curve_eq ι h₁ Q)
      have h_lattice_mem_2 := (existence_of_differentiable_determinant_function Q z hz.symm).1 phi_bound
      rcases hs.2.2.2 z h_lattice_mem_2 with hz₁ | ⟨t, ht, hzt⟩
      · exact absurd (gaussian_embedding_property (by rw [← hz, (kernel_equals_lattice hF hL₁ z).2 hz₁, map_zero]))
          h0
      · exact Finset.mem_image.2 ⟨t, ht, gaussian_embedding_property (by rw [hT t ht, ← hz, jacobian_eq z t hzt])⟩
  have h_neg_coeff_zero : ∀ Q ∈ s.image T, -Q ∈ s.image T := by
    intro Q hQ
    rw [hS] at hQ ⊢
    exact ⟨neg_ne_zero.2 hQ.1, by rw [map_neg, hQ.2, neg_zero]⟩
  refine ⟨φ, s.image T, hS, ?_, ?_⟩
  ·
    intro g P
    have : CharZero (AlgebraicClosure F) := ι.charZero
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
    obtain ⟨τ, hτ⟩ := exists_ring_equiv_conjugating_embeddings ι (ι.comp (g : AlgebraicClosure F →+* _))
    have h_tau_fixes_map : ∀ a, τ (σ a) = σ a := fun a ↦ by
      rw [← h_partition_2, hτ, RingHom.comp_apply]
      exact congrArg ι (g.commutes a)
    have tau_le_bound : ∀ W : WeierstrassCurve F, (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := fun W ↦ by
      rw [map_map]
      congr 1
      ext a
      simp [h_tau_fixes_map]
    have injectivity_proof : ∀ z, Ψ (weierstrass_point_map _ L₁ z) = weierstrass_point_map _ L₂ (τ (σ α) * z) := by
      rw [h_tau_fixes_map]
      exact hΨ
    have key := point_map_commutes_with_tau hF τ (tau_le_bound W₁) (tau_le_bound W₂) hL₁ hL₂ hmul hΨ injectivity_proof
    have hg : ∀ x, τ (ι x) = ι (g x) := fun x ↦ hτ x
    apply h_gauss_emb
    rw [hφ, weierstrass_p_galois_equivariance W₁ σ ι h₁ τ (tau_le_bound W₁) g hg, ← key, ← hφ,
      weierstrass_p_galois_equivariance W₂ σ ι h₂ τ (tau_le_bound W₂) g hg]
  ·
    intro P hP
    obtain ⟨z, hz⟩ := surjective_affine_map hF hL₁ (point_map_of_curve_eq ι h₁ P)
    have h_lattice_mem_2 : z ∉ L'.lattice := fun h ↦ hP ((existence_of_differentiable_determinant_function P z hz.symm).2 h)
    have hz₁ : z ∉ L₁.lattice := fun h ↦ h_lattice_mem_2 (hle h)
    have hxP := weierstrass_xp_commutes_with_embedding ι h₁ hF hL₁ hz₁ hz.symm
    have h_prod_ne_zero : ∀ t ∈ s, ι (affine_point_to_element (T t)) = weierstrass_x_coord_valuation_height_bounds_5_2 (W₁.map σ) L₁ t := fun t ht ↦
      weierstrass_xp_commutes_with_embedding ι h₁ hF hL₁ (hs.2.1 t ht).2 (hT t ht)
    have hzt : ∀ t ∈ s, z - t ∉ L₁.lattice := fun t ht h ↦
      h_lattice_mem_2 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
    have h_embedding_eq : ∀ t ∈ s, ι (affine_point_to_element (P - T t)) = weierstrass_x_coord_valuation_height_bounds_5_2 (W₁.map σ) L₁ (z - t) := by
      intro t ht
      refine weierstrass_xp_commutes_with_embedding ι h₁ hF hL₁ (hzt t ht) ?_
      rw [map_sub, hT t ht, ← hz, sub_eq_iff_eq_add, ← additivity_main_theorem hF hL₁, sub_add_cancel]
    refine ⟨fun Q hQ hx ↦ ?_, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ
      have e : L₁.weierstrassP z = L₁.weierstrassP t := by
        have e' := congrArg ι hx
        rw [hxP, h_prod_ne_zero t ht, weierstrass_x_coord_valuation_height_bounds_5_2, weierstrass_x_coord_valuation_height_bounds_5_2] at e'
        exact sub_left_injective e'
      rcases (hF L₁).2 z hz₁ t (hs.2.1 t ht).2 e with h | h
      · exact h_lattice_mem_2 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
      · exact h_lattice_mem_2 (by simpa using sub_mem (hle h) (hs.2.1 t ht).1)
    · apply ι.injective
      have h_witness_17 : σ α * z ∉ L₂.lattice := fun h ↦ h_lattice_mem_2 ((hL' z).2 h)
      have hx₂ : ι (affine_point_to_element (φ P)) = weierstrass_x_coord_valuation_height_bounds_5_2 (W₂.map σ) L₂ (σ α * z) :=
        weierstrass_xp_commutes_with_embedding ι h₂ hF hL₂ h_witness_17 (by rw [hφ, ← hz, hΨ])
      have hsym : ∑ Q ∈ s.image T, affine_point_to_element (P + Q) = ∑ Q ∈ s.image T, affine_point_to_element (P - Q) :=
        Finset.sum_nbij' (fun Q ↦ -Q) (fun Q ↦ -Q) h_neg_coeff_zero h_neg_coeff_zero (fun Q _ ↦ neg_neg Q)
          (fun Q _ ↦ neg_neg Q) (fun Q _ ↦ by rw [sub_neg_eq_add])
      have hsum : ∑ t ∈ s, (ι (affine_point_to_element (P - T t)) - ι (affine_point_to_element (T t))) =
          ∑ t ∈ s, (L₁.weierstrassP (z - t) - L₁.weierstrassP t) :=
        Finset.sum_congr rfl fun t ht ↦ by rw [h_embedding_eq t ht, h_prod_ne_zero t ht, weierstrass_x_coord_valuation_height_bounds_5_2, weierstrass_x_coord_valuation_height_bounds_5_2]; ring
      rw [Finset.sum_sub_distrib, hsym, ← Finset.sum_sub_distrib, Finset.sum_image injective_t, hx₂]
      simp only [map_sub, map_mul, map_pow, map_inv₀, map_add, map_div₀, map_sum, map_ofNat, h_partition_2,
        hxP, hsum]
      obtain ⟨nonvanishing_product_lambda_action_and_filtration, -⟩ := weierstrass_p_scaled_by_lattice_isogeny beta_ne_zero hL' hs z
      rw [weierstrass_x_coord_valuation_height_bounds_5_2, weierstrass_x_coord_valuation_height_bounds_5_2, nonvanishing_product_lambda_action_and_filtration, map_b₂, map_b₂]
      ring

end valuation_height_bounds_4
