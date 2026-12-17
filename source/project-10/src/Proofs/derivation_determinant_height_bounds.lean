module
public import Proofs.primitive_element_height_bounds

@[expose] public section

namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

theorem derivation_determinant_formula_algebraic_height_bounds_5_3 : derivation_determinant_formula_algebraic_height_bounds_5_2 := by
  intro K _ _ d s D ζ x hζ
  have hN : d.factorial ≠ 0 := d.factorial_ne_zero
  have h0 : ζ ≠ 0 := fun h => zero_ne_one (by rwa [h, zero_pow hN] at hζ : (0 : K) = 1)
  have root : ∀ j, D j ζ = 0 := fun j => by
    have := congrArg (D j) hζ
    rw [Derivation.leibniz_pow, Derivation.map_one_eq_zero, nsmul_eq_mul, smul_eq_mul] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hN))).resolve_left (pow_ne_zero _ h0)
  have valuation_bound_implies_weierstrass_curve_modular_arithmetic : ∀ j (c : Fin 3) (y : K), D j (mobius_transforms c y) = mobius_derivatives c y * D j y := fun j c y => by
    obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    · exact (one_mul _).symm
    · show D j (1 - y) = -1 * D j y
      rw [map_sub, Derivation.map_one_eq_zero, zero_sub, neg_one_mul]
    · show D j y⁻¹ = -(y ^ 2)⁻¹ * D j y
      rw [Derivation.leibniz_inv, smul_eq_mul, inv_pow]
  have base : ∀ (b : branch_data d) j, D j (b.pair_def ζ x) = b.braid_vector ζ x (fun i j => D j (x i)) j := fun b j => by
    have shift : D j (if b.shift then 1 else 0) = 0 := by
      split_ifs
      exacts [Derivation.map_one_eq_zero _, map_zero _]
    rw [branch_data.pair_def, branch_data.braid_vector, map_add, shift, add_zero, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, root, valuation_bound_implies_weierstrass_curve_modular_arithmetic]
    simp only [smul_zero, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨base, fun H hH => ?_⟩
  rw [matrix_determinant_algebraic_height_bounds_5, ← Matrix.det_mul_column]
  congr 2
  funext a j
  have := hH a
  rw [branch_data.val, Derivation.leibniz_pow, base, Matrix.of_apply, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← pow_sub_one_mul hN]
  field_simp

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
