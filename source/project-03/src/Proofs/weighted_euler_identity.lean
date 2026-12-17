module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem weighted_homogeneous_euler_identity {R : Type*} [CommRing R] (a b δ : ℕ) (f : MvPolynomial (Fin 2) R)
    (hf : f.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) δ) :
    (a : MvPolynomial (Fin 2) R) * X 0 * pderiv 0 f + (b : MvPolynomial (Fin 2) R) * X 1 * pderiv 1 f =
      (δ : MvPolynomial (Fin 2) R) * f := by
  have key : ∀ m ∈ f.support,
      (a : MvPolynomial (Fin 2) R) * X 0 * pderiv 0 (monomial m (f.coeff m)) +
        (b : MvPolynomial (Fin 2) R) * X 1 * pderiv 1 (monomial m (f.coeff m)) =
      (δ : MvPolynomial (Fin 2) R) * monomial m (f.coeff m) := by
    intro m hm
    have hw : Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) m = δ := hf (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
    simp only [bounded_height_framework.diophantine_approximation_bounds_2.wt, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hw
    rw [mul_assoc, mul_assoc, X_mul_pderiv_monomial, X_mul_pderiv_monomial, nsmul_eq_mul, nsmul_eq_mul, ← hw]
    push_cast
    ring
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl key

theorem euler_frobenius_identity (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (hΨ : IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) Ψ δ) :
    (a : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * X 0 ^ p * pderiv 0 (reduce_phi_mod_p p Ψ) ^ p + (b : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * X 1 ^ p * pderiv 1 (reduce_phi_mod_p p Ψ) ^ p =
      (δ : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * reduce_phi_mod_p p Ψ ^ p := by
  haveI : CharP (base_ring_p p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (base_ring_p p)).injective p
  haveI : CharP (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) p := charP_of_injective_algebraMap (algebraMap (base_ring_p p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p)).injective p
  have hn : ∀ n : ℕ, (n : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hf : (reduce_phi_mod_p p Ψ).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) δ := by
    intro d hd
    apply hΨ
    intro h0
    apply hd
    rw [reduce_phi_mod_p, coeff_map, h0, map_zero]
  calc (a : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * X 0 ^ p * pderiv 0 (reduce_phi_mod_p p Ψ) ^ p + (b : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * X 1 ^ p * pderiv 1 (reduce_phi_mod_p p Ψ) ^ p
      = ((a : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * X 0 * pderiv 0 (reduce_phi_mod_p p Ψ) + (b : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * X 1 * pderiv 1 (reduce_phi_mod_p p Ψ)) ^ p := by
        rw [add_pow_char, mul_pow, mul_pow, mul_pow, mul_pow, hn, hn]
    _ = ((δ : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * reduce_phi_mod_p p Ψ) ^ p := by rw [weighted_homogeneous_euler_identity a b δ _ hf]
    _ = (δ : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * reduce_phi_mod_p p Ψ ^ p := by rw [mul_pow, hn]

theorem lo_of_X_i (p : ℕ) [Fact p.Prime] (i : Fin 2) : lo p (X i) = X (pair_to_fin2 i 0) := by
  simp [lo]

theorem weighted_homogeneous_coeff_identities_from_congruences (const_coeff_cong : constant_coeff_congruence_weighted_homogeneity_frobenius_approximation) (h_linear_coeff_cong : linear_coeff_congruence) : weighted_homogeneous_coeff_identities := by
  intro p _ a b δ Ψ hΨ
  have hE := congrArg (lo p) (euler_frobenius_identity p a b δ Ψ hΨ)
  simp only [map_add, map_mul, map_pow, map_natCast, lo_of_X_i] at hE
  rw [h_linear_coeff_cong p Ψ, const_coeff_cong p Ψ]
  simp only [pair_shift, auxiliary_poly_b, auxiliary_poly_a, artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_neg, Polynomial.eval₂_pow, Polynomial.eval₂_natCast, Polynomial.eval₂_C, Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_mul, map_pow, map_natCast, lo_of_X_i]
  constructor
  · linear_combination (-(X (pair_to_fin2 1 1) : computable_with_exp_bound (base_ring_p p) uniform_degree_two)) * hE
  · linear_combination (-(X (pair_to_fin2 0 1) : computable_with_exp_bound (base_ring_p p) uniform_degree_two)) * hE

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
