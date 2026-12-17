import Proofs.descent_approximation_lift
import Proofs.abelian_scheme_isogeny
import Proofs.polynomial_growth_integral
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework
open Matrix integral_symplectic_embedding

theorem bounded_witness_exists (witt_trunc_lift : matrix_determinant_diophantine_approximation.monic_polynomial_separation) : bounded_height_decomposition_descent_approximation_framework := fun m => by
  choose c hc using main_reduction_to_integral_matrices witt_trunc_lift m
  refine ⟨(Finset.range (m + 1)).sup c, fun ψ a X u h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero ⟨Q₀, q0, q_bracket_bound⟩ => ?_⟩
  obtain ⟨g, gl_int_to_matrix_R, U, Z, z, k⟩ := hc (digit_weighted_with_piecewise_gamma a) _ (Finset.le_sup (Finset.mem_range_succ_iff.2 ((Polynomial.natDegree_le_of_dvd (minpoly_dvd_charpoly a)
    a.charpoly_monic.ne_zero).trans_eq ((charpoly_natDegree_eq_dim a).trans (Fintype.card_fin m))))) ψ a X u rfl h1 h2
    ((eq_neg_of_add_eq_zero_left h3).trans (mul_neg _ _).symm) h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero ⟨Q₀, pos_def_iff.1 q0, q_bracket_bound.trans (mul_neg _ _).symm⟩
  have : ∀ i, ∃ τ ∈ matrix_quadratic_form_bounds.symm_implies g, matrix_quadratic_form_bounds.cast_to_complex τ = U i := fun i => by
    obtain ⟨x, y, a, b, e⟩ := sq_implies (z i).1.1 (z i).1.2
    exact ⟨of fun i j => ⟨x i j, y i j⟩, ⟨Matrix.ext fun i j => Complex.ext (congrFun₂ a i j) (congrFun₂ (pos_def_iff.1 b).1 i j), b⟩, e.symm⟩
  choose τ t1 t2 using this
  refine ⟨g, gl_int_to_matrix_R, τ, Z, fun i => ⟨t1 i, (t2 i).symm ▸ (z i).2.1, (z i).2.2⟩, fun Q j e B p1 p2 two_pow_le_ack_three pow_four_le_two_pow ad_H_is_diagonalizable hecke_Hv_satisfies_condition prime_bound_3 => ?_⟩
  obtain ⟨φ, φ', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := k Q j e B (pos_def_iff.1 p1) p2 ((eq_neg_of_add_eq_zero_left two_pow_le_ack_three).trans (mul_neg _ _).symm)
    (fun i => have ⟨a, b, c, d, f, g, h⟩ := pow_four_le_two_pow i; ⟨a, b, c, d, f, g, h⟩) ad_H_is_diagonalizable hecke_Hv_satisfies_condition prime_bound_3
  exact ⟨φ, φ', a1, a2, a3, by rw [t2, t2]; exact a_le_t_minus_invR_times_J_with_Q, by exact_mod_cast ackermann_bound_by_A⟩
end almost_complex_lattice_automorphic.descent_approximation_framework
