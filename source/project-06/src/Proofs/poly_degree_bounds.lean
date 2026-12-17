module
public import Proofs.height_bound_auxiliary

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : main_estimates_and_descent g p) :
    main_estimates_and_descent g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem mv_polynomial_exists_decomposition {σ : Type} (p : MvPolynomial σ ℤ) : ∃ g, main_estimates_and_descent g p := by
  set s := ∑ a ∈ p.support, (p.coeff a).natAbs
  refine ⟨p.totalDegree + s, Nat.le_add_right _ _, ?_⟩
  calc s ≤ 2 ^ s := (Nat.lt_two_pow_self).le
    _ ≤ 2 ^ (p.totalDegree + s) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)

theorem approx_monotone_in_bound_v2 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_rational_expression g w x) : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, kernel_nonzero, heq⟩ := hx
  exact ⟨a, b, integrality_degree_monotone_polynomial_homogenization_lift h ha, integrality_degree_monotone_polynomial_homogenization_lift h hb, kernel_nonzero, heq⟩

theorem property_monotone_degree_transcendence_basis_existence_3_3 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, hz⟩

end bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
