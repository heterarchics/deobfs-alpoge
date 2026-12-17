module
public import Proofs.polynomial_size_bounds
public import Proofs.poly_resultant_factorization
public import Proofs.bounded_poly_approximation_mono
public import Proofs.bounded_data_structures
public import Proofs.trace_frame_map_poly
public import Proofs.poly_div_mod_expansion
import all Proofs.trace_frame_map_poly

@[expose] public section

noncomputable section

open NumberField Polynomial
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G)
  {i b : ℕ}
include hG

theorem hilbert_iancu_data.model_bounded.size_bound_single_element {κ : Type} {L : hilbert_iancu_data κ F} (hL : L.model_bounded (make_size_from_height_scaled F J) (G^[i] b))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h_approx_cond_2 : L.good_pair_condition_lattice_auxiliary_polynomial n m) {x y : K} (hxy : transcendental_pair_structure x y L.G)
    {η : Frame F K} (hη : η.T = L.var_image x) {u : K} (hu : approximable_by_bounded_polys F J x y (G^[i] b) u)
    (hreg : η.is_integral_over_adjoin u) : (make_size_from_height_scaled F J).poly_height_instance.size (η.trace_polynomial u) ≤ G^[i + 120] b := by
  obtain ⟨P, Q, hP, hQ, h_log_height_nonneg_2, hPQ⟩ := hu
  have cont_diff_composed : n ≤ G^[i] b := by
    rw [← h_approx_cond_2.coeff_one_degree_le.nat_degree_equals_A_degree]
    exact (make_size_from_height_scaled F J).poly_height_instance.natDegree_bounded_by_family hG hL.eqn_poly
  have iterate_bound_5 : m ≤ G^[i] b := by
    rw [← h_approx_cond_2.coeff_one_degree_le_2.nat_degree_equals_A_degree]
    exact (make_size_from_height_scaled F J).natDegree_bounded_by_family hG hL.poly
  obtain ⟨U, D, hU, hD, hdvd, hD0⟩ := (make_size_from_height_scaled F J).exists_divisibility_factorization hG hn hm h_approx_cond_2.coeff_one_degree_le h_approx_cond_2.coeff_one_degree_le_2 h_approx_cond_2.unit
    cont_diff_composed iterate_bound_5 hL.eqn_poly hQ hL.poly hL.centre hL.radius hL.branch_inverse_value
  have hxy' : transcendental_pair_structure x y (L.G.map (mapRingHom (RingHom.id F))) := by simpa using hxy
  have h_degree_bound_6 : aevalAeval x y (Q.map (mapRingHom (RingHom.id F))) ≠ 0 := by simpa using h_log_height_nonneg_2
  have h_d_nonempty : D ≠ 0 := by simpa using hD0 F K (RingHom.id F) x y hxy' h_degree_bound_6
  have h_n_pow_four_le_q : aevalAeval x y (U * Q) = aeval (L.var_image x) D := by
    obtain ⟨W, hW⟩ := hdvd
    have h := congrArg (aevalAeval x y) hW
    rw [map_sub, map_mul, map_mul, hxy.aeval_eq_zero, zero_mul, aevalAeval_C, sub_eq_zero] at h
    rw [map_mul, h, hilbert_iancu_data.var_image, hilbert_iancu_data.derivative_poly, aeval_comp]
  have hmul : aeval η.T D * u = aevalAeval x y (P * U) := by
    rw [hη, ← h_n_pow_four_le_q, map_mul, map_mul, ← hPQ]
    ring
  have pred_trace := Frame.poly_map_mul_polynomial hreg D
  rw [hmul, frame_map_eq_transformed_poly h_approx_cond_2 hn hm hxy _ hη] at pred_trace
  have h_product_bound_6 : (make_size_from_height_scaled F J).half_module.size (P * U) ≤ G^[i + 51] b :=
    (make_size_from_height_scaled F J).half_module.dual_scalar_mul_le hG (hG.up hP (by omega)) hU
  have hT : (make_size_from_height_scaled F J).poly_height_instance.size (iterated_coeff_sum n m L.G L.π (P * U)) ≤ G^[i + 77] b :=
    (make_size_from_height_scaled F J).size_of_polynomial_construction_bound hG (hG.up cont_diff_composed (by omega)) (hG.up iterate_bound_5 (by omega))
      (hG.up hL.eqn_poly (by omega)) (hG.up hL.poly (by omega)) h_product_bound_6
  have h_linear_map_3 : (make_size_from_height_scaled F J).poly_height_instance.size (C L.ρ * X + C L.b) ≤ G^[i + 3] b :=
    (make_size_from_height_scaled F J).poly_height_instance.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG
      ((make_size_from_height_scaled F J).poly_height_instance.dual_scalar_mul_le hG (hG.up ((make_size_from_height_scaled F J).constant_poly_size_bound hG hL.radius) (by omega))
        ((make_size_from_height_scaled F J).indeterminate_size_bound hG))
      (hG.up ((make_size_from_height_scaled F J).constant_poly_size_bound hG hL.centre) (by omega))
  have hcomp : (make_size_from_height_scaled F J).poly_height_instance.size ((iterated_coeff_sum n m L.G L.π (P * U)).comp (C L.ρ * X + C L.b)) ≤
      G^[i + 81] b :=
    (make_size_from_height_scaled F J).comp_size_bound hG hT (hG.up h_linear_map_3 (by omega))
  exact hG.up (size_bound_of_quotient hG h_d_nonempty (by rw [mul_comm]; exact pred_trace.symm) hcomp
    (hG.up hD (by omega))) (by omega)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
