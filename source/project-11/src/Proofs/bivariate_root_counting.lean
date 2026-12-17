import Proofs.poly_factor_height_bound

namespace multivariate_polynomial_homogeneous.counting_degree_bounds
open NumberField Module bounded_height_framework _root_.diophantine_approximation_height_bounds

theorem height_bound_bivariate_root_counting_degree_bounds (δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* height_bound_transcendence.algebraic_closure_Q_galois_stabilizer_arithmetic) (G : MvPolynomial (Fin 2) K) (η : ℝ) (hδ : G.totalDegree ≤ δ)
    (hG : height_bound_transcendence.good_polynomial_height_bound_transcendence (MvPolynomial.map i G)) (hη : ∀ m, ht (G.coeff m) ≤ η) (x y : K)
    (h : MvPolynomial.eval ![x, y] G = 0) :
    max (ht x) (ht y) ≤ (15 * δ * finrank ℚ K : ℝ) ^ (2 * 10 ^ 9 * finrank ℚ K) *
      (1 + η + Real.log |(discr K : ℝ)|) +
        (15 * δ * finrank ℚ K : ℝ) ^ (4 * 10 ^ 16 * finrank ℚ K) :=
  have both := half_module _ δ K i G η rfl hδ hG hη ![x, y] h
  max_le (both 0) (both 1)

end multivariate_polynomial_homogeneous.counting_degree_bounds
