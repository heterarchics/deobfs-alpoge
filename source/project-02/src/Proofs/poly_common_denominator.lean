module
public import Proofs.rational_poly_denominator
public import Proofs.polynomial_height_finiteness
public import Proofs.degree_monotonicity

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.polynomial_height_finiteness

open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

theorem polynomial_common_denominator_existence (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k : ℕ) {N : ℕ}
    (f : Fin N → P.K) (g₀ g₁ : ℕ) (hb : good_index_and_degree_bound g₁ P T m k f) (hfr : gaussian_space_structure g₁ P m k f) :
    ∃ (g : ℕ) (q : MvPolynomial (Fin (P.M + 1)) ℤ) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ),
      g₀ ≤ g ∧ good_index_and_degree_bound g P T m k f ∧ gaussian_space_structure g P m k f ∧ (∀ i, bounded_height_number_field_structure g (p i)) ∧
        aeval P.x q ≠ 0 ∧ ∀ i, aeval P.x q * f i = aeval P.x (p i) := by
  obtain ⟨q, p, hq, hp⟩ := finite_set_common_denominator_polynomial_height_finiteness P f
  choose s hs using fun i => every_poly_has_finite_height (p i)
  have hle : ∀ i, s i ≤ ∑ j, s j := fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
  refine ⟨g₀ + g₁ + ∑ j, s j, q, p, by omega, pair_degree_monotone (by omega) hb,
    monotone_in_g_without_type (by omega) hfr, fun i => poly_degree_monotone_algebraic_independence_bounding ((hle i).trans (Nat.le_add_left _ _)) (hs i),
    hq, hp⟩

end bounded_height_framework.height_bound_counting_lift.polynomial_height_finiteness
