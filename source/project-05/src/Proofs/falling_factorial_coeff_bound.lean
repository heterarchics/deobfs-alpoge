module

public import Proofs.power_values_separable_poly
import Proofs.falling_factorial_separable

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Polynomial bounded_height_framework.V.algebraic_independence_bounding

private noncomputable def integer_falling_factorial_product (J : ℕ) : ℤ[X] := ∏ i ∈ Finset.range J, (X - C (i : ℤ))

private theorem integer_product_maps_to_rational_product (J : ℕ) :
    (integer_falling_factorial_product J).map (Int.castRingHom ℚ) = falling_factorial_polynomial J := by
  simp [integer_falling_factorial_product, falling_factorial_polynomial, Polynomial.map_prod]

private theorem integer_product_nat_degree (J : ℕ) : (integer_falling_factorial_product J).natDegree = J := by
  rw [integer_falling_factorial_product, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]

private theorem coeff_bound_mul_X_algebraic_height_bounds_2_2 {p : ℤ[X]} {B : ℤ} (hB : 0 ≤ B) (h : ∀ k, |p.coeff k| ≤ B)
    (k : ℕ) : |(p * X).coeff k| ≤ B := by
  cases k with
  | zero => simpa using hB
  | succ k => simpa using h k

private theorem integer_product_coeff_bound (J k : ℕ) :
    |(integer_falling_factorial_product J).coeff k| ≤ (((J + 1) ^ J : ℕ) : ℤ) := by
  induction J generalizing k with
  | zero => simp [integer_falling_factorial_product, coeff_one]; split_ifs <;> simp
  | succ J ih =>
    rw [integer_falling_factorial_product, Finset.prod_range_succ, ← integer_falling_factorial_product, mul_sub, coeff_sub, mul_comm _ (C _),
      coeff_C_mul]
    have hX := coeff_bound_mul_X_algebraic_height_bounds_2_2 (by positivity) ih k
    calc |(integer_falling_factorial_product J * X).coeff k - (J : ℤ) * (integer_falling_factorial_product J).coeff k|
        ≤ (((J + 1) ^ J : ℕ) : ℤ) + J * (((J + 1) ^ J : ℕ) : ℤ) := by
          refine (abs_sub _ _).trans (add_le_add hX ?_)
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (ih k) (Nat.cast_nonneg _)
      _ = (((J + 1) ^ (J + 1) : ℕ) : ℤ) := by push_cast; ring
      _ ≤ (((J + 1 + 1) ^ (J + 1) : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ _) _

private theorem product_polynomial_satisfies_property {g J : ℕ} (left_kernel_of_one_minus_eps : J ≤ g) :
    int_poly_bounded_by (max g ((g + 1) ^ g)) (integer_falling_factorial_product J) := by
  refine ⟨(integer_product_nat_degree J).le.trans (left_kernel_of_one_minus_eps.trans (le_max_left _ _)), fun k => ?_⟩
  refine (integer_product_coeff_bound J k).trans ?_
  have : (J + 1) ^ J ≤ (g + 1) ^ g :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) left_kernel_of_one_minus_eps)
  exact_mod_cast this.trans (le_max_right _ _)

theorem lift_condition_chain_result : implication_chain_1_algebraic_height_bounds_2 := by
  intro G G' hL hS g d J hd left_kernel_of_one_minus_eps F _ _ hF x hx
  have h_bounded_3 := hL.1
  have hg₁ : max g ((g + 1) ^ g) ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine max_le (h_bounded_3.le_iterate_self 1 g) (le_trans ?_ (h_bounded_3.2 g))
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hG : (G (max g ((g + 1) ^ g)) : ℝ) ≤ G' g := by
    exact_mod_cast hL.le (h_bounded_3.iterate_bound_apply_g hg₁) (by norm_num)
  have is_unit_preserved_under_ring_map := integer_product_maps_to_rational_product J
  have h := hS _ d (integer_falling_factorial_product J) (hd.trans (le_max_left _ _)) (product_polynomial_satisfies_property left_kernel_of_one_minus_eps)
    (is_unit_preserved_under_ring_map ▸ (main_result_4 J).1) F hF x (by rwa [is_unit_preserved_under_ring_map])
  rw [is_unit_preserved_under_ring_map] at h
  have hε : 1 / ((max g ((g + 1) ^ g) : ℕ) + 1 : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (max g ((g + 1) ^ g))])
      (by positivity)
  have hx0 := height_elem_nonneg x
  dsimp only at h ⊢
  nlinarith [mul_le_mul_of_nonneg_right hε hx0]

end valuation_height_bounds_4.algebraic_height_bounds
