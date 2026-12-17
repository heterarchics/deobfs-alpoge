import Proofs.fast_growing_bounds_algebraic
import Proofs.tower_exp_growth_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open MvPolynomial

theorem iterated_map_bound_tower_exp_and_integral_bounds {k R : ℕ} (h : 4 * k ≤ R) : power_2^[k] R ≤ A 1 R := (A_iterate_bound h).trans (ack_le_ack (by omega) le_rfl)
theorem A_lower_bound_shift {k R : ℕ} (b : growth_param_conditions R) (h : k ≤ 16384 := by omega) : power_2^[k] R ≤ A 1 R := iterated_map_bound_tower_exp_and_integral_bounds (by unfold growth_param_conditions at b; omega)
section
variable {K σ τ α : Type} [CommRing K] {R R' : ℕ} {x y : K} {P Q : MvPolynomial σ K} {s : Finset α}
theorem complex_ball_monotone (h : vanishing_ideal_cone_geometry R x) (l : R ≤ R') : vanishing_ideal_cone_geometry R' x := cost_structure.mono h l
theorem predicate_implies_R_at_least_one (h : vanishing_ideal_cone_geometry R x) : 1 ≤ R := cost_structure.good_pair_M_positive h
theorem int_abs_le_implies_bounded {c : ℤ} (h : |c| ≤ R) (p : 1 ≤ R) : vanishing_ideal_cone_geometry R (c : K) := int_is_algebraic_bounded h p
theorem zero_bounded_tower_exp_and_integral_bounds (p : 1 ≤ R) : vanishing_ideal_cone_geometry R (0 : K) := zero_is_algebraic_bounded p
theorem bounded_add_tower_exp_and_integral_bounds (h : vanishing_ideal_cone_geometry R x) (h' : vanishing_ideal_cone_geometry R y) (l : 2 ≤ R) : vanishing_ideal_cone_geometry (power_2^[4] R) (x + y) := cost_structure.add h h' l
theorem bounded_mul_tower_exp_and_integral_bounds (h : vanishing_ideal_cone_geometry R x) (h' : vanishing_ideal_cone_geometry R y) (l : 2 ≤ R) : vanishing_ideal_cone_geometry (power_2^[4] R) (x * y) := cost_structure.mul h h' l
theorem bounded_finsum {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, vanishing_ideal_cone_geometry R (f a)) : vanishing_ideal_cone_geometry (power_2^[4] R) (∑ a ∈ s, f a) := integral_sum c h
theorem bounded_finprod {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, vanishing_ideal_cone_geometry R (f a)) : vanishing_ideal_cone_geometry (power_2^[4] R) (∏ a ∈ s, f a) := integral_prod_x c h
theorem valuation_monotone_tower_exp_and_integral_bounds (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds R P) (l : R ≤ R') : monomial_product_eval_multilinear_expansion_and_weighted_bounds R' P := multiplicative_submultiplicative.mono h l
theorem constant_polynomial_valuation (h : vanishing_ideal_cone_geometry R x) : monomial_product_eval_multilinear_expansion_and_weighted_bounds R (C x : MvPolynomial σ K) := integral_constant_mv_polynomial h
theorem mvpoly_variable_in_norm_set (l : 1 ≤ R) (i : σ) : monomial_product_eval_multilinear_expansion_and_weighted_bounds R (X i : MvPolynomial σ K) := variable_has_bounded_degree l i
theorem valuation_finsum {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, monomial_product_eval_multilinear_expansion_and_weighted_bounds R (f a)) : monomial_product_eval_multilinear_expansion_and_weighted_bounds (power_2^[4] R) (∑ a ∈ s, f a) := sum_bounded_degree c h
variable [Fintype σ] (n : Fintype.card σ ≤ R)
include n
theorem valuation_finprod_tower_exp_and_integral_bounds {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, monomial_product_eval_multilinear_expansion_and_weighted_bounds R (f a)) : monomial_product_eval_multilinear_expansion_and_weighted_bounds (power_2^[8] R) (∏ a ∈ s, f a) :=
  prod_bounded_degree n c h
theorem valuation_mul_tower_exp_and_integral_bounds (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds R P) (h' : monomial_product_eval_multilinear_expansion_and_weighted_bounds R Q) (l : 2 ≤ R) : monomial_product_eval_multilinear_expansion_and_weighted_bounds (power_2^[8] R) (P * Q) := multiplicative_submultiplicative.mul n h h' l
theorem valuation_bind [Fintype τ] (n' : Fintype.card τ ≤ R) (l : 2 ≤ R) {f : τ → MvPolynomial σ K} {T : MvPolynomial τ K}
    (h : ∀ i, monomial_product_eval_multilinear_expansion_and_weighted_bounds R (f i)) (t : monomial_product_eval_multilinear_expansion_and_weighted_bounds R T) : monomial_product_eval_multilinear_expansion_and_weighted_bounds (power_2^[28] R) (bind₁ f T) := bind_bounded_degree n n' l h t
end
variable {K : Type} [Field K] {R : ℕ} {z : K}
theorem bounded_inv_tower_exp_and_integral_bounds (h : vanishing_ideal_cone_geometry R z) : vanishing_ideal_cone_geometry R z⁻¹ := cost_structure.inv_2 h
theorem root_of_bounded_poly_bounded {p : Polynomial K} (l : 2 ≤ R) (p0 : p ≠ 0) (d : p.natDegree ≤ R) (h : ∀ i, vanishing_ideal_cone_geometry R (p.coeff i)) (e : p.eval z = 0) :
    vanishing_ideal_cone_geometry (power_2^[8] R) z := integral_root_polynomial l p0 d h e

end fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
