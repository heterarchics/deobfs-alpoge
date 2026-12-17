module
public import Proofs.polynomial_size_bounds
public import Proofs.bounded_poly_approximation_mono
public import Proofs.polynomial_lifting_pointwise

@[expose] public section

noncomputable section

open NumberField Polynomial
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G)
  {i b : ℕ}
include hG

theorem transcendental_pair_structure.polynomial_size_bound_iteration {x y : K} {E N : F[X][Y]} (h : transcendental_pair_structure x y E)
    (hE : (make_size_from_height_scaled F J).half_module.size E ≤ G^[i] b) (hN : N.degree < E.natDegree)
    (hu : approximable_by_bounded_polys F J x y (G^[i] b) (aevalAeval x y N)) :
    (make_size_from_height_scaled F J).half_module.size N ≤ G^[i + 60] b := by
  obtain ⟨P, Q, hP, hQ, h_log_height_nonneg_2, hPQ⟩ := hu
  have := h.finite_dimensional_extension_adjoin_eval_coefficients
  have he_exists : E.natDegree ≤ G^[i] b := (make_size_from_height_scaled F J).poly_height_instance.natDegree_bounded_by_family hG hE
  have h_intro_43 : Q.natDegree ≤ G^[i] b := (make_size_from_height_scaled F J).poly_height_instance.natDegree_bounded_by_family hG hQ
  obtain ⟨u, v, -, -, huv, -, boolean_component_weight⟩ := (make_size_from_height_scaled F J).poly_height_instance.resultant_bezout_coefficients_bound hG hE hQ he_exists h_intro_43 le_rfl le_rfl
    (Or.inl h.power_basis_setup_degree_positive.ne')
  have hr0 : resultant E Q E.natDegree Q.natDegree ≠ 0 := by
    intro h0
    have hn := h.aeval_resultant_eq_norm Q le_rfl
    rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hn
    exact h_log_height_nonneg_2 hn
  have key : N * C (resultant E Q E.natDegree Q.natDegree) = (P * v) %ₘ E := by
    refine sub_eq_zero.1 (h.power_basis_linear_independence ?_ ?_)
    · refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul_C hr0]
        exact hN
      · exact (degree_modByMonic_lt _ h.monic).trans_eq (degree_eq_natDegree h.monic.ne_zero)
    · have h_e_eq_zero := h.aeval_eq_zero
      have hB := congrArg (aevalAeval x y) huv
      have infimum_related_value := congrArg (aevalAeval x y) (modByMonic_add_div (P * v) E)
      simp only [map_add, map_mul, map_sub, h_e_eq_zero, zero_mul, add_zero, zero_add] at hB infimum_related_value ⊢
      linear_combination (-(aevalAeval x y N)) * hB + (aevalAeval x y v) * hPQ - infimum_related_value
  have h_matrix_identity : (make_size_from_height_scaled F J).half_module.size (P * v) ≤ G^[i + 10] b :=
    (make_size_from_height_scaled F J).half_module.dual_scalar_mul_le hG (hG.up hP (by omega)) boolean_component_weight
  have infimum_related_value : (make_size_from_height_scaled F J).half_module.size ((P * v) %ₘ E) ≤ G^[i + 18] b :=
    (make_size_from_height_scaled F J).poly_height_instance.valuation_bound_poly_mod_iterated hG h_matrix_identity (hG.up hE (by omega))
  have hres : (make_size_from_height_scaled F J).poly_height_instance.size (resultant E Q E.natDegree Q.natDegree) ≤ G^[i + 5] b :=
    (make_size_from_height_scaled F J).poly_height_instance.resultant_size_bound_monomial_size_bound_group hG hE hQ he_exists h_intro_43
  have h_deg : ∀ j, (make_size_from_height_scaled F J).poly_height_instance.size (N.coeff j) ≤ G^[i + 35] b := fun j => by
    have hc := (make_size_from_height_scaled F J).poly_height_instance.coeff_bound_via_house hG infimum_related_value j
    have hj : N.coeff j * resultant E Q E.natDegree Q.natDegree = ((P * v) %ₘ E).coeff j := by
      rw [← key, coeff_mul_C]
    exact size_bound_of_quotient hG hr0 hj hc (hG.up hres (by omega))
  have h_det_nonzero : N.natDegree ≤ G^[i + 35] b :=
    hG.up ((natDegree_le_of_degree_le hN.le).trans he_exists) (by omega)
  exact hG.up ((make_size_from_height_scaled F J).poly_height_instance.poly_size_bound_from_degree_and_coeffs hG h_det_nonzero h_deg) (by omega)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
