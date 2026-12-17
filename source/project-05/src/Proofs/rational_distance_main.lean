module

public import Proofs.sextic_lift_chain
public import Proofs.height_galois_invariance
public import Proofs.valuation_height_properties

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open diophantine_approximation_height_bounds

private theorem dist_sq_via_conjugation {F : Type} [Field F] [CharZero F] (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ)
    (hφ : ∀ x, φ (τ x) = starRingEnd ℂ (φ x)) (x y : F) :
    ((dist (φ x) (φ y) : ℝ) : ℂ) ^ 2 = φ ((x - y) * τ (x - y)) := by
  rw [map_mul, hφ, Complex.mul_conj, Complex.normSq_eq_norm_sq, map_sub, dist_eq_norm]
  push_cast
  rfl

theorem hypothesis_implies_rational_distance_main : hypothesis_implies_rational_distance := by
  intro log_height_rational_bound F _ _ τ φ hφ b x y hx hy ⟨t, hdist⟩
  refine ⟨t, (log_height_rational_bound F t (2 * b + 1)).2 ?_, hdist⟩
  have hsq : (t : F) ^ 2 = (x - y) * τ (x - y) := by
    apply φ.injective
    rw [← dist_sq_via_conjugation τ φ hφ, hdist, map_pow, map_ratCast]
    push_cast
    rfl
  have house_pow_le_pow_house := valuation_height_bounds_4.ht_pow (t : F) 2
  have hmul := valuation_height_bounds_4.height_mul_le_add_height_bound_algebraic_independence (x - y) (τ (x - y))
  have hsub := valuation_height_bounds_4.ht_sub_le x y
  rw [hsq, Nat.cast_ofNat] at house_pow_le_pow_house
  rw [height_galois_invariance_theorem F τ] at hmul
  have nonvanishing_log_representation := Real.log_two_lt_d9
  push_cast
  linarith

end valuation_height_bounds_4.algebraic_height_bounds
