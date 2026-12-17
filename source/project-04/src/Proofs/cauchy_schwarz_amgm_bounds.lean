import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace cauchy_schwarz_and_amgm_bounds

open scoped ComplexConjugate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation complex_hessian_quadratic_form_main_multivariable_approximation)

theorem g_dominates_double (X U V t : ℝ) (ht : 0 < t) (hx_ne_zero : 0 ≤ X) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (h : X ^ 2 ≤ U * V) : 2 * X ≤ t * U + t⁻¹ * V := by
  have key : 2 * t * X ≤ t ^ 2 * U + V := by
    by_contra hc
    push Not at hc
    have h0 : 0 ≤ t ^ 2 * U + V := by positivity
    have h1 : (t ^ 2 * U + V) ^ 2 < (2 * t * X) ^ 2 := by
      exact pow_lt_pow_left₀ hc h0 (by norm_num)
    nlinarith [sq_nonneg (t ^ 2 * U - V), mul_pos ht ht]
  have e : t * U + t⁻¹ * V = (t ^ 2 * U + V) / t := by
    field_simp
  rw [e, le_div_iff₀ ht]
  linarith

theorem sesquilinear_form_smul {n : ℕ} (v a : complex_vector_main_multivariable_approximation n) (r : ℝ) :
    shifted_pair v (r • a) = (r : ℂ) * shifted_pair v a := by
  unfold shifted_pair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

theorem cone_squared_norm_nonnegativity {n : ℕ} (v : complex_vector_main_multivariable_approximation n) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem cauchy_schwarz_inequality_cauchy_schwarz_and_amgm_bounds {n : ℕ} (v a : complex_vector_main_multivariable_approximation n) : ‖shifted_pair v a‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v * squared_norm_sum_main_multivariable_approximation a := by
  have h1 : ‖shifted_pair v a‖ ≤ ∑ j, ‖v j‖ * ‖a j‖ := by
    unfold shifted_pair
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_conj]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) (fun j => ‖a j‖)
  calc ‖shifted_pair v a‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖a j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ squared_norm_sum_main_multivariable_approximation v * squared_norm_sum_main_multivariable_approximation a := h2

theorem re_mul_conj_bound (b r : ℂ) : (b * conj r).re ≤ ‖b‖ * ‖r‖ :=
  (Complex.re_le_norm _).trans (le_of_eq (by rw [norm_mul, Complex.norm_conj]))

end cauchy_schwarz_and_amgm_bounds

theorem cauchy_schwarz_and_amgm_bounds : inner_product_norm := by
  intro h_intro_46 n τ ψ y v a b F A L f t ε ht hε hF hτ hL hf
  open cauchy_schwarz_and_amgm_bounds in
  have hE : 0 < Real.exp (-ψ y) := Real.exp_pos _
  have h_eq_to_matrix : Real.exp (-ψ y) ≤ Real.exp (-f) := Real.exp_le_exp.2 (by linarith)
  have exp_nilpotent_intertiner : Real.exp (ψ y) = (Real.exp (-ψ y))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have h_lift_preserves_pair : ‖shifted_pair v (Real.exp (-ψ y) • a)‖ = Real.exp (-ψ y) * ‖shifted_pair v a‖ := by
    rw [bounded_height_framework.height_bound_conjectures_2.main_implication_framework.cauchy_schwarz_and_amgm_bounds.sesquilinear_form_smul, norm_mul, Complex.norm_of_nonneg hE.le]
  have hΛ : τ y * L ≤ τ y * main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation ψ y a := mul_le_mul_of_nonneg_left hL hτ
  set E := Real.exp (-ψ y) with h_e_def_2
  set Λ := main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation ψ y a
  set lt := main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation τ y a
  set r := complex_derivative_of_real τ y a
  set P := shifted_pair v a
  refine ⟨fun hA hQ hP => ?_, fun hlt h_lt_2 => ?_⟩
  · set Q := τ y * L - lt - ‖r‖ ^ 2 / A with q_zero_eq
    have hasFDeriv_re_of_hasDerivAt := bounded_height_framework.height_bound_conjectures_2.main_implication_framework.cauchy_schwarz_and_amgm_bounds.re_mul_conj_bound b r
    have h_shift_degree_eq : 2 * (‖b‖ * ‖r‖) ≤ A * ‖b‖ ^ 2 * E⁻¹ + ‖r‖ ^ 2 * E / A := by
      rw [← div_eq_mul_inv, div_add_div _ _ hE.ne' hA.ne', le_div_iff₀ (mul_pos hE hA)]
      nlinarith [sq_nonneg (A * ‖b‖ - E * ‖r‖)]
    have hsum : log_matrix_defect τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)) =
        (τ y * Λ - lt) * E + A * ‖b‖ ^ 2 * E⁻¹ - 2 * (b * (starRingEnd ℂ) r).re := by
      unfold log_matrix_defect
      rw [exp_nilpotent_intertiner]
      ring
    have hD : Q * E ≤ log_matrix_defect τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)) := by
      rw [hsum]
      have e1 : Q * E = (τ y * L - lt) * E - ‖r‖ ^ 2 * E / A := by
        rw [q_zero_eq]; ring
      rw [e1]
      nlinarith
    have affine_theta_formula : 0 ≤ F * Q := mul_nonneg hF hQ
    have hX : (E * ‖P‖) ^ 2 ≤ (F * Real.exp (-f)) * (Q * E) := by
      calc (E * ‖P‖) ^ 2 = E ^ 2 * ‖P‖ ^ 2 := by ring
        _ ≤ E ^ 2 * (F * Q) := mul_le_mul_of_nonneg_left hP (by positivity)
        _ = (F * Q * E) * E := by ring
        _ ≤ (F * Q * E) * Real.exp (-f) :=
          mul_le_mul_of_nonneg_left h_eq_to_matrix (mul_nonneg affine_theta_formula hE.le)
        _ = (F * Real.exp (-f)) * (Q * E) := by ring
    have h2 := bounded_height_framework.height_bound_conjectures_2.main_implication_framework.cauchy_schwarz_and_amgm_bounds.g_dominates_double
      (E * ‖P‖) (F * Real.exp (-f)) (Q * E) t ht
      (by positivity) (by positivity) (mul_nonneg hQ hE.le) hX
    rw [h_lift_preserves_pair]
    have h3 : t⁻¹ * (Q * E) ≤
        t⁻¹ * (log_matrix_defect τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y))) :=
      mul_le_mul_of_nonneg_left hD (inv_nonneg.2 ht.le)
    linarith
  · have hd : log_matrix_defect τ ψ y a 0 = (τ y * Λ - lt) * E := by
      unfold log_matrix_defect
      simp
      rfl
    have ha := bounded_height_framework.height_bound_conjectures_2.main_implication_framework.cauchy_schwarz_and_amgm_bounds.cone_squared_norm_nonnegativity a
    have fatou_component := bounded_height_framework.height_bound_conjectures_2.main_implication_framework.cauchy_schwarz_and_amgm_bounds.cone_squared_norm_nonnegativity v
    have hpos : 0 ≤ (τ y * Λ - lt) * E + ε ^ 2 * main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation a * E := by
      have : 0 ≤ τ y * Λ - lt + ε ^ 2 * main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation a := by linarith
      nlinarith
    have hX : (E * ‖P‖) ^ 2 ≤
        (ε * main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation a * E) * (ε * main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation v * Real.exp (-f)) := by
      have hcs := bounded_height_framework.height_bound_conjectures_2.main_implication_framework.cauchy_schwarz_and_amgm_bounds.cauchy_schwarz_inequality_cauchy_schwarz_and_amgm_bounds v a
      calc (E * ‖P‖) ^ 2 = E ^ 2 * ‖P‖ ^ 2 := by ring
        _ ≤ E ^ 2 * (main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation v * main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation a) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation a * main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation v * E) * E := by ring
        _ ≤ (main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation a * main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation v * E) * (ε ^ 2 * Real.exp (-f)) :=
          mul_le_mul_of_nonneg_left h_lt_2 (by positivity)
        _ = (ε * main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation a * E) * (ε * main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation v * Real.exp (-f)) := by ring
    have h2 := bounded_height_framework.height_bound_conjectures_2.main_implication_framework.cauchy_schwarz_and_amgm_bounds.g_dominates_double
      (E * ‖P‖) (ε * main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation a * E) (ε * main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation v * Real.exp (-f)) 1 one_pos
      (by positivity) (by positivity) (by positivity) hX
    rw [h_lift_preserves_pair, hd]
    have h3 : 0 ≤ t⁻¹ * ((τ y * Λ - lt) * E + ε ^ 2 * main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation a * E) :=
      mul_nonneg (inv_nonneg.2 ht.le) hpos
    have e : t⁻¹ * ((τ y * Λ - lt) * E) + (t⁻¹ * ε ^ 2 + ε) * (main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation a * E) +
        ε * (main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation v * Real.exp (-f)) =
        t⁻¹ * ((τ y * Λ - lt) * E + ε ^ 2 * main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation a * E) +
        ε * main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation a * E + ε * main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation v * Real.exp (-f) := by ring
    rw [e]
    simp only [one_mul, inv_one] at h2
    linarith

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
