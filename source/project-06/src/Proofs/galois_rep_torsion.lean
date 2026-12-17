module

public import Proofs.torsion_descent_height

@[expose] public section

namespace valuation_height_bounds_3

open WeierstrassCurve

variable {F : Type} [Field F] {W : WeierstrassCurve F}

open Classical in
private theorem identity_element_left_mul (T : weierstrass_points_algebraic_closure W) : galois_action_on_weierstrass_points W 1 T = T := by
  cases T <;> rfl

open Classical in
private theorem galois_action_mul_apply (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : weierstrass_points_algebraic_closure W) : galois_action_on_weierstrass_points W (σ * τ) T = galois_action_on_weierstrass_points W σ (galois_action_on_weierstrass_points W τ T) := by
  cases T <;> rfl

open Classical in
private theorem galois_action_preserves_range {p : ℕ} {e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W}
    (he : full_p_torsion_embedding W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : galois_action_on_weierstrass_points W σ (e v) ∈ e.range := by
  refine he.2 _ ?_
  have boolean_component_weight : p • v = 0 := by
    ext i
    simp
  rw [← map_nsmul, ← map_nsmul, boolean_component_weight, map_zero, map_zero]

theorem galois_representation_from_torsion_valuation_height_bounds_5_2 : galois_representation_from_torsion_valuation_height_bounds_5_3 := by
  classical
  intro F _ _ W p _ e he
  choose a ha using galois_action_preserves_range he
  have hmul (σ τ) (v) : a (σ * τ) v = a σ (a τ v) :=
    he.1 (by rw [ha, galois_action_mul_apply, ← ha τ, ← ha σ])
  have house_one_le_one_house_function_and_theta_polynomials (v) : a 1 v = v := he.1 (by rw [ha, identity_element_left_mul])
  have bound_add_diophantine_approximation_bounds_7 (σ) (v w) : a σ (v + w) = a σ v + a σ w :=
    he.1 (by rw [map_add, ha, ha, ha, map_add, map_add])
  let l σ : (Fin 2 → ZMod p) →ₗ[ZMod p] Fin 2 → ZMod p :=
    (AddMonoidHom.mk' (a σ) (bound_add_diophantine_approximation_bounds_7 σ)).toZModLinearMap p
  let m : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) :=
    { toFun σ := LinearMap.toMatrix' (l σ)
      map_one' := by
        rw [← LinearMap.toMatrix'_id]
        exact congrArg _ (LinearMap.ext house_one_le_one_house_function_and_theta_polynomials)
      map_mul' σ τ := by
        rw [← LinearMap.toMatrix'_comp]
        exact congrArg _ (LinearMap.ext (hmul σ τ)) }
  refine ⟨m.toHomUnits, fun σ v => ?_⟩
  change _ = e ((LinearMap.toMatrix' (l σ)).mulVec v)
  rw [LinearMap.toMatrix'_mulVec]
  exact (ha σ v).symm

end valuation_height_bounds_3
