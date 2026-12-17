module
public import Proofs.bounded_polynomial_approximation
public import Proofs.poly_size_bounds
public import Proofs.adjoin_integral_degree
public import Proofs.partial_derivative_polynomials

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding NumberField Polynomial
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {E : F[X][Y]}
  (hE : transcendental_pair_structure x y E) (h_trans_3 : (make_size_from_height_scaled F J).half_module.size E ≤ G^[i] b)
include hG hE h_trans_3

omit hG hE h_trans_3 in
private theorem derivation_division_rule_instance (d : Derivation F K K) (n : ℕ) :
    approximable_by_bounded_polys F J x y n (d x / d x) := by
  by_cases h0 : d x = 0
  · rw [h0, div_zero]
    exact approximable_by_bounded_polys.zero_2
  · rw [div_self h0]
    exact approximable_by_bounded_polys.multiset_nil

omit hG hE h_trans_3 [NumberField F] in
private theorem derivation_aeval_quotient_rule (d : Derivation F K K) (R : F[X][Y]) :
    d (aevalAeval x y R) / d x =
      aevalAeval x y (unary_op R) * (d x / d x) + aevalAeval x y (derivative R) * (d y / d x) := by
  rw [derivation_aeval_formula_linear_recurrence_and_polynomial_bounds, add_div, mul_div_assoc, mul_div_assoc]

omit hE h_trans_3 in
private theorem derivation_bound_propagation_step (d : Derivation F K K) {j : ℕ} {R : F[X][Y]}
    (hR : (make_size_from_height_scaled F J).half_module.size R ≤ G^[j] b) (hy : approximable_by_bounded_polys F J x y (G^[j + 18] b) (d y / d x)) :
    approximable_by_bounded_polys F J x y (G^[j + 20] b) (d (aevalAeval x y R) / d x) := by
  rw [derivation_aeval_quotient_rule]
  have galois_root_ge_one : approximable_by_bounded_polys F J x y (G^[j + 18] b) (aevalAeval x y (unary_op R)) :=
    approximable_by_bounded_polys.eval (hG.up ((make_size_from_height_scaled F J).transform_size_bound hG hR) (by omega))
  have h_approximable_result : approximable_by_bounded_polys F J x y (G^[j + 18] b) (aevalAeval x y (derivative R)) :=
    approximable_by_bounded_polys.eval (hG.up ((make_size_from_height_scaled F J).product_ball.derivative_size_bound hG hR) (by omega))
  exact approximable_by_bounded_polys.add hG (approximable_by_bounded_polys.mul hG galois_root_ge_one (derivation_division_rule_instance d _))
    (approximable_by_bounded_polys.mul hG h_approximable_result hy)

theorem transcendental_pair_structure.derivation_iterated_bound (d : Derivation F K K) {w : K}
    (hw : approximable_by_bounded_polys F J x y (G^[i] b) w) : approximable_by_bounded_polys F J x y (G^[i + 26] b) (d w / d x) := by
  have h_winding_integral : aevalAeval x y (derivative E) ≠ 0 := fun h0 => by
    have hd := hE.power_basis_linear_independence (by
      rw [← degree_eq_natDegree hE.monic.ne_zero]
      exact degree_derivative_lt hE.monic.ne_zero) h0
    exact hE.power_basis_setup_degree_positive.ne' (derivative_eq_zero.1 hd)
  have hdy : d y / d x = -(aevalAeval x y (unary_op E) / aevalAeval x y (derivative E)) * (d x / d x) := by
    have hc := derivation_aeval_formula_linear_recurrence_and_polynomial_bounds d x y E
    rw [hE.aeval_eq_zero, map_zero] at hc
    have h2 : aevalAeval x y (derivative E) * (aevalAeval x y (unary_op E) / aevalAeval x y (derivative E)) =
        aevalAeval x y (unary_op E) := mul_div_cancel₀ _ h_winding_integral
    have h3 : d y = -(aevalAeval x y (unary_op E) / aevalAeval x y (derivative E)) * d x := by
      apply mul_left_cancel₀ h_winding_integral
      linear_combination (-1 : K) * hc + d x * h2
    rw [h3, mul_div_assoc]
  have h_eval_ne_prob : approximable_by_bounded_polys F J x y (G^[i + 16] b) (aevalAeval x y (unary_op E)) :=
    approximable_by_bounded_polys.eval ((make_size_from_height_scaled F J).transform_size_bound hG h_trans_3)
  have approx_bounded_poly : approximable_by_bounded_polys F J x y (G^[i + 16] b) (aevalAeval x y (derivative E)) :=
    approximable_by_bounded_polys.eval (hG.up ((make_size_from_height_scaled F J).product_ball.derivative_size_bound hG h_trans_3) (by omega))
  have hy : approximable_by_bounded_polys F J x y (G^[i + 18] b) (d y / d x) := by
    rw [hdy]
    exact approximable_by_bounded_polys.mul hG (approximable_by_bounded_polys.neg_mem_2 (approximable_by_bounded_polys.property_closed_under_division hG h_eval_ne_prob approx_bounded_poly))
      (derivation_division_rule_instance d _)
  obtain ⟨P, Q, hP, hQ, h_log_height_nonneg_2, hq_bound⟩ := hw
  have hw' : approximable_by_bounded_polys F J x y (G^[i] b) w := ⟨P, Q, hP, hQ, h_log_height_nonneg_2, hq_bound⟩
  have hdP := derivation_bound_propagation_step hG d hP hy
  have const_in_ideal := derivation_bound_propagation_step hG d hQ hy
  have v_le_bound_expr : d w / d x = (d (aevalAeval x y P) / d x - w * (d (aevalAeval x y Q) / d x)) / aevalAeval x y Q := by
    rw [eq_div_iff h_log_height_nonneg_2, ← hq_bound, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  rw [v_le_bound_expr]
  have hsub := approximable_by_bounded_polys.sub_2 hG (hdP.up hG (j := i + 21) (by omega)) (approximable_by_bounded_polys.mul hG (hw'.up hG (j := i + 20) (by omega)) const_in_ideal)
  have hQs : approximable_by_bounded_polys F J x y (G^[i] b) (aevalAeval x y Q) := approximable_by_bounded_polys.eval hQ
  exact (approximable_by_bounded_polys.property_closed_under_division hG (hsub.up hG (j := i + 22) (by omega)) (hQs.up hG (by omega))).up hG (by omega)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
