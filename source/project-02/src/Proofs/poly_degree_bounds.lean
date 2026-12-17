module
public import Proofs.height_bound_auxiliary

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : bounded_height_number_field_structure g p) :
    bounded_height_number_field_structure g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem every_poly_has_finite_height {σ : Type} (p : MvPolynomial σ ℤ) : ∃ g, bounded_height_number_field_structure g p := by
  set s := ∑ a ∈ p.support, (p.coeff a).natAbs
  refine ⟨p.totalDegree + s, Nat.le_add_right _ _, ?_⟩
  calc s ≤ 2 ^ s := (Nat.lt_two_pow_self).le
    _ ≤ 2 ^ (p.totalDegree + s) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)

theorem approx_monotone_in_bound_v2 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_rational_expression g w x) : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, kernel_nonzero, heq⟩ := hx
  exact ⟨a, b, poly_degree_monotone_algebraic_independence_bounding h ha, poly_degree_monotone_algebraic_independence_bounding h hb, kernel_nonzero, heq⟩

theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

end bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
