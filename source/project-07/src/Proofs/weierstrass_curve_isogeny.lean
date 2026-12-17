module
public import Proofs.weierstrass_p_galois
public import Proofs.galois_descent_invariant

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

section Galois

variable {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
  (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)

omit [NumberField F] in
private theorem x_coordinate_commutes_with_map (T : weierstrass_points_algebraic_closure W) :
    affine_point_to_element (galois_action_on_weierstrass_points W g T) = g (affine_point_to_element T) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact (map_zero g).symm
  · rfl

omit [NumberField F] in
private theorem y_coordinate_commutes_with_map (T : weierstrass_points_algebraic_closure W) :
    point_y_coord (galois_action_on_weierstrass_points W g T) = g (point_y_coord T) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact (map_zero g).symm
  · rfl

omit [NumberField F] in
open Classical in
private theorem curve_map_injective : Function.Injective (galois_action_on_weierstrass_points W g) :=
  Point.map_injective (W' := W) (f := (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F))

end Galois

private theorem x_rep_zero_equals_x_coord {K : Type} [Field K] {W : WeierstrassCurve K}
    {Q : W.toAffine.Point} (hQ : Q ≠ 0) : Q.xRep 0 = affine_point_to_element Q := by
  rcases Q with _ | ⟨x, y, h⟩
  · exact absurd rfl hQ
  · rw [Point.xRep_some]
    rfl

theorem analytic_to_algebraic_isogeny_from_period_pair (hU : existence_of_period_pair_valuation_height_bounds_5_2) (hF : weierstrass_p_surjectivity_and_fiber_structure) :
    analytic_to_algebraic_isogeny_conjecture_valuation_height_bounds_5_2 := by
  classical
  intro F _ _ W₁ W₂ hΔ₁ delta_ne_zero ⟨σ, L₁, L₂, α, hL₁, hL₂, hα, hmul⟩
  obtain ⟨φ, S, hS, h_extra_37, hx⟩ :=
    isogeny_formula_weierstrass_p hU hF W₁ W₂ hΔ₁ σ hL₁ hL₂ hα hmul
  have himage : ∀ g, S.image (galois_action_on_weierstrass_points W₁ g) = S := fun g ↦ by
    refine Finset.eq_of_subset_of_card_le (fun T hT ↦ ?_)
      (Finset.card_image_of_injective S (curve_map_injective W₁ g)).ge
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨kernel_nonzero, hφ⟩ := (hS T').mp hT'
    refine (hS _).mpr ⟨fun h ↦ kernel_nonzero ?_, by rw [h_extra_37, hφ, map_zero]⟩
    exact curve_map_injective W₁ g (h.trans (map_zero _).symm)
  have h_valuation_bound_5 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (product_of_squares S).map (g : AlgebraicClosure F →+* AlgebraicClosure F) = product_of_squares S := fun g ↦ by
    rw [← product_squares_map _ (galois_action_on_weierstrass_points W₁ g) (curve_map_injective W₁ g) (x_coordinate_commutes_with_map W₁ g),
      himage]
  have h_param_bound_5 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (derivative_like_polynomial S).map (g : AlgebraicClosure F →+* AlgebraicClosure F) = derivative_like_polynomial S := fun g ↦ by
    have hW : (W₁.baseChange (AlgebraicClosure F)).map
        (g : AlgebraicClosure F →+* AlgebraicClosure F) = W₁.baseChange (AlgebraicClosure F) :=
      WeierstrassCurve.map_baseChange W₁ (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)
    rw [← derivative_like_map _ hW (galois_action_on_weierstrass_points W₁ g) (curve_map_injective W₁ g) (x_coordinate_commutes_with_map W₁ g)
      (y_coordinate_commutes_with_map W₁ g), himage]
  have hcg : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      g (∑ T ∈ S, affine_point_to_element T) = ∑ T ∈ S, affine_point_to_element T := fun g ↦ by
    rw [map_sum]
    conv_rhs => rw [← himage g]
    rw [Finset.sum_image fun _ _ _ _ h ↦ curve_map_injective W₁ g h]
    simp only [x_coordinate_commutes_with_map]
  let Q : Polynomial (AlgebraicClosure F) :=
    C (algebraMap F _ (α⁻¹ ^ 2)) * ((X + C (algebraMap F _ (W₁.b₂ / 12)) - C (∑ T ∈ S, affine_point_to_element T)) *
      product_of_squares S + C (algebraMap F _ (1 / 2)) * derivative_like_polynomial S) -
      C (algebraMap F _ (W₂.b₂ / 12)) * product_of_squares S
  have h_mem_univ_2 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      Q.map (g : AlgebraicClosure F →+* AlgebraicClosure F) = Q := fun g ↦ by
    simp only [Q, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, map_X, map_C, h_valuation_bound_5,
      h_param_bound_5, RingHom.coe_coe, AlgEquiv.commutes, hcg]
  obtain ⟨g₀, hg₀⟩ := galois_invariant_polynomial_descends h_valuation_bound_5
  obtain ⟨f₀, hf₀⟩ := galois_invariant_polynomial_descends h_mem_univ_2
  refine ⟨φ, f₀, g₀, ?_, h_extra_37, fun P hP ↦ ?_⟩
  · refine Set.Finite.to_subtype ((S.finite_toSet.union (Set.finite_singleton 0)).subset
      fun T hT ↦ ?_)
    by_cases h0 : T = 0
    · exact Or.inr h0
    · exact Or.inl ((hS T).mpr ⟨h0, AddMonoidHom.mem_ker.mp hT⟩)
  obtain ⟨hu, group_convolution_form⟩ := hx P hP
  rcases P with _ | ⟨u, v, h⟩
  · exact (hP (map_zero φ)).elim
  have h0 : (0 : weierstrass_points_algebraic_closure W₁) ∉ S := fun h ↦ ((hS 0).mp h).1 rfl
  have hneg : ∀ T ∈ S, -T ∈ S := fun T hT ↦ by
    obtain ⟨kernel_nonzero, hφ⟩ := (hS T).mp hT
    exact (hS _).mpr ⟨neg_ne_zero.mpr kernel_nonzero, by rw [map_neg, hφ, neg_zero]⟩
  have hsum := derivative_like_eval_identity S h0 hneg h hu
  rw [x_rep_zero_equals_x_coord hP, Point.xRep_some, Matrix.cons_val_zero, ← eval_map_algebraMap,
    ← eval_map_algebraMap, hg₀, hf₀]
  refine ⟨product_squares_nonzero S hu, ?_⟩
  rw [group_convolution_form]
  have hpx : affine_point_to_element (Point.some u v h : weierstrass_points_algebraic_closure W₁) = u := rfl
  simp only [Q, hpx, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, Finset.sum_sub_distrib,
    map_pow, map_inv₀, map_div₀, map_ofNat, map_one]
  linear_combination ((algebraMap F (AlgebraicClosure F) α)⁻¹ ^ 2 / 2) * hsum

end valuation_height_bounds_4
