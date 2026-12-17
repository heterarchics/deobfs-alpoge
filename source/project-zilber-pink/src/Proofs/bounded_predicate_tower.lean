import Proofs.fast_growing_bounds_algebraic
import Proofs.tower_exp_growth_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open MvPolynomial

theorem iterate_bound_le_A {k R : ℕ} (h : 4 * k ≤ R) : nat_poly_bound_growth_bound_predicates^[k] R ≤ A 1 R := (iterated_ack5_le_ack6 h).trans (ack_le_ack (by omega) le_rfl)
theorem iterated_map_bound_bounded_k {k R : ℕ} (b : growth_param_conditions R) (h : k ≤ 16384 := by omega) : nat_poly_bound_growth_bound_predicates^[k] R ≤ A 1 R := iterate_bound_le_A (by unfold growth_param_conditions at b; omega)
section
variable {K σ τ α : Type} [CommRing K] {R R' : ℕ} {x y : K} {P Q : MvPolynomial σ K} {s : Finset α}
theorem denominator_monotone (h : vanishing_ideal_cone_geometry R x) (l : R ≤ R') : vanishing_ideal_cone_geometry R' x := theta_function_properties_trace_identities_and_valuation_bounds.mono h l
theorem predicate_implies_R_at_least_one (h : vanishing_ideal_cone_geometry R x) : 1 ≤ R := theta_function_properties_trace_identities_and_valuation_bounds.to_nat_primrec h
theorem alpha_k_is_integer {c : ℤ} (h : |c| ≤ R) (p : 1 ≤ R) : vanishing_ideal_cone_geometry R (c : K) := int_is_algebraic_bounded h p
theorem zero_bounded_tower_exp_and_integral_bounds (p : 1 ≤ R) : vanishing_ideal_cone_geometry R (0 : K) := zero_is_algebraic_bounded p
theorem bounded_add_tower_exp_and_integral_bounds (h : vanishing_ideal_cone_geometry R x) (h' : vanishing_ideal_cone_geometry R y) (l : 2 ≤ R) : vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[4] R) (x + y) := theta_function_properties_trace_identities_and_valuation_bounds.add h h' l
theorem set_closed_under_mul_representation_galois_scaled_hom (h : vanishing_ideal_cone_geometry R x) (h' : vanishing_ideal_cone_geometry R y) (l : 2 ≤ R) : vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[4] R) (x * y) := theta_function_properties_trace_identities_and_valuation_bounds.mul h h' l
theorem bounded_finsum {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, vanishing_ideal_cone_geometry R (f a)) : vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[4] R) (∑ a ∈ s, f a) := integral_sum c h
theorem bounded_finprod {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, vanishing_ideal_cone_geometry R (f a)) : vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[4] R) (∏ a ∈ s, f a) := integral_prod_2 c h
theorem mv_poly_height_bound_mono (h : analytic_path_structure R P) (l : R ≤ R') : analytic_path_structure R' P := multiplicative_submultiplicative.mono h l
theorem constant_polynomial_valuation (h : vanishing_ideal_cone_geometry R x) : analytic_path_structure R (C x : MvPolynomial σ K) := integral_constant_mv_polynomial h
theorem variable_satisfies (l : 1 ≤ R) (i : σ) : analytic_path_structure R (X i : MvPolynomial σ K) := variable_has_bounded_degree l i
theorem valuation_finsum {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, analytic_path_structure R (f a)) : analytic_path_structure (nat_poly_bound_growth_bound_predicates^[4] R) (∑ a ∈ s, f a) := sum_bounded_degree c h
variable [Fintype σ] (n : Fintype.card σ ≤ R)
include n
theorem product_card_bound_analytic_combinatorics {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, analytic_path_structure R (f a)) : analytic_path_structure (nat_poly_bound_growth_bound_predicates^[8] R) (∏ a ∈ s, f a) :=
  prod_bounded_degree n c h
theorem mv_poly_height_bound_mul (h : analytic_path_structure R P) (h' : analytic_path_structure R Q) (l : 2 ≤ R) : analytic_path_structure (nat_poly_bound_growth_bound_predicates^[8] R) (P * Q) := multiplicative_submultiplicative.mul n h h' l
theorem valuation_bind [Fintype τ] (n' : Fintype.card τ ≤ R) (l : 2 ≤ R) {f : τ → MvPolynomial σ K} {T : MvPolynomial τ K}
    (h : ∀ i, analytic_path_structure R (f i)) (t : analytic_path_structure R T) : analytic_path_structure (nat_poly_bound_growth_bound_predicates^[28] R) (bind₁ f T) := bind_bounded_degree n n' l h t
end
variable {K : Type} [Field K] {R : ℕ} {z : K}
theorem property_preserved_under_inverse (h : vanishing_ideal_cone_geometry R z) : vanishing_ideal_cone_geometry R z⁻¹ := theta_function_properties_trace_identities_and_valuation_bounds.action_preserves_membership h
theorem root_of_bounded_poly_bounded {p : Polynomial K} (l : 2 ≤ R) (p0 : p ≠ 0) (d : p.natDegree ≤ R) (h : ∀ i, vanishing_ideal_cone_geometry R (p.coeff i)) (e : p.eval z = 0) :
    vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[8] R) z := integral_root_polynomial l p0 d h e

end fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
