import Proofs.admissibility_existence_properties
import Proofs.polynomial_tower_bound

namespace bounded_height_framework.diophantine_approximation_bounds_2

def tower_bound_explicit_diophantine_approximation_bounds_3 (d t : ℕ) : ℕ := 2 ^ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000

theorem log_of_nonneg_diophantine_approximation_bounds_3_3 (f : Polynomial ℤ) : 0 ≤ Real.log (complexification_and_tensor_lift f) := by
  rcases f.support.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · simp [complexification_and_tensor_lift, h]
  · refine Real.log_nonneg ((show (1 : ℝ) ≤ |(f.coeff i : ℝ)| by
      exact_mod_cast Int.one_le_abs (Polynomial.mem_support_iff.1 hi)).trans ?_)
    exact Finset.single_le_sum (f := fun j => |(f.coeff j : ℝ)|) (fun j _ => abs_nonneg _) hi

theorem bound_monotonicity_diophantine_approximation_bounds_3 {C C' : ℕ → ℕ → ℕ} (h : ∀ d t, 2 ≤ d → C d t ≤ C' d t) (hC : computable_irrationality_measure C) :
    computable_irrationality_measure C' := fun d t hd f hf hirr α hα S hS x y hx hy hxy hY =>
  hC d t hd f hf hirr α hα S hS x y hx hy hxy <| le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h d t hd)) (by
    have h₁ := log_of_nonneg_diophantine_approximation_bounds_3_3 f
    have h₂ : 0 ≤ sum_logs_of_set S := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg l
    linarith)) hY

theorem poly_bound_at_shifted_degree (d t : ℕ) : D.growth_bound_monotonicity.Poly (d + t) 30 (aux_32ndt (aux_param_d_t (d + 2) t) (d + 2) (aux_param_t t) + 1) := by
  have nonvanishing_log_representation : Nat.log 2 (d + 2) < d + 2 := Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (by omega))
  have hd : D.growth_bound_monotonicity.Poly (d + t) 1 d := by rw [D.growth_bound_monotonicity.Poly, pow_one]; omega
  have ht : D.growth_bound_monotonicity.Poly (d + t) 1 t := by rw [D.growth_bound_monotonicity.Poly, pow_one]; omega
  have hl : D.growth_bound_monotonicity.Poly (d + t) 1 (Nat.log 2 (d + 2)) := by rw [D.growth_bound_monotonicity.Poly, pow_one]; omega
  generalize d + t = y at hd ht hl ⊢
  delta aux_32ndt aux_param_d_t aux_param_t
  apply D.growth_bound_monotonicity.Poly.mono
  case h =>
    repeat' with_reducible first
        | assumption | apply D.growth_bound_monotonicity.Poly.add | apply D.growth_bound_monotonicity.Poly.mul | apply D.growth_bound_monotonicity.Poly.sub_2
        | apply D.growth_bound_monotonicity.Poly.pow | apply D.growth_bound_monotonicity.tower_bound_def_polynomial_tower_bound_algebra.add | apply D.growth_bound_monotonicity.tower_bound_def_polynomial_tower_bound_algebra.mul | apply D.growth_bound_monotonicity.tower_bound_def_polynomial_tower_bound_algebra.sub_2
        | apply D.growth_bound_monotonicity.tower_bound_def_polynomial_tower_bound_algebra.pow | apply D.growth_bound_monotonicity.Poly.poly_implies_tower_bound
        | exact D.growth_bound_monotonicity.Poly.const 1 (by decide) | exact D.growth_bound_monotonicity.Poly.const 3 (by decide)
        | exact D.growth_bound_monotonicity.Poly.const 5 (by decide)
  decide

theorem exponential_inequality_diophantine_approximation_bounds_3 (d t : ℕ) : 2 ^ (2 * (aux_param_d_t (d + 2) t - 1)) ≤ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) := by
  have hL : 2 ^ (Nat.log 2 (d + 2) + 1) ≤ 2 * d + 4 := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show d + 2 ≠ 0 by omega)
    omega
  have hn : 2 * (aux_param_d_t (d + 2) t - 1) = (Nat.log 2 (d + 2) + 1) * (24 * (t + 1) ^ 2) + 2 := by
    have : aux_param_d_t (d + 2) t - 1 = 12 * (Nat.log 2 (d + 2) + 1) * (t + 1) ^ 2 + 1 := by unfold aux_param_d_t; omega
    rw [this]
    ring
  rw [hn, pow_add 2, pow_mul 2, pow_add (2 * d + 4)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hL _) (Nat.pow_le_pow_left (by omega) _)

theorem poly_bound_at_tower_degree (d t : ℕ) : D.growth_bound_monotonicity.Poly ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)) 30
    (bound_r_m_N (2 * (aux_param_d_t (d + 2) t - 1)) (aux_32ndt (aux_param_d_t (d + 2) t) (d + 2) (aux_param_t t))) := by
  rw [D.growth_bound_monotonicity.Poly, bound_r_m_N]
  exact (((Nat.pow_le_pow_left (poly_bound_at_shifted_degree d t) _).trans
    (Nat.pow_le_pow_right (by positivity) (exponential_inequality_diophantine_approximation_bounds_3 d t))).trans_eq (pow_right_comm _ _ _)).trans
    (Nat.pow_le_pow_left (by omega) _)

theorem bounded_by_tower (d t : ℕ) : auxiliary_expression_c (iterated_bound_from_threshold tower_double_exp_bound.auxiliary_bound_gaussian_theta_transformations) d t ≤ tower_bound_explicit_diophantine_approximation_bounds_3 d t := by
  have nonvanishing_log_representation : Nat.log 2 (d + 2) < d + 2 := Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (by omega))
  have hz : d + t + 2 ≤ (d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) :=
    (pow_one (d + t + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega))))
  have slope_eq_lambda := poly_bound_at_tower_degree d t
  show D.growth_bound_monotonicity.tower_bound_def_polynomial_tower_bound_algebra ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)) 16000 _
  generalize (d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) = z at hz slope_eq_lambda ⊢
  have hd : D.growth_bound_monotonicity.Poly z 1 d := by rw [D.growth_bound_monotonicity.Poly, pow_one]; omega
  have ht : D.growth_bound_monotonicity.Poly z 1 t := by rw [D.growth_bound_monotonicity.Poly, pow_one]; omega
  have hl : D.growth_bound_monotonicity.Poly z 1 (Nat.log 2 (d + 2)) := by rw [D.growth_bound_monotonicity.Poly, pow_one]; omega
  delta auxiliary_expression_c iterated_bound_from_threshold aux_c_d aux_j0qk tower_double_exp_bound.auxiliary_bound_gaussian_theta_transformations complexity_threshold_value aux_final aux_combined
  generalize bound_r_m_N (2 * (aux_param_d_t (d + 2) t - 1)) (aux_32ndt (aux_param_d_t (d + 2) t) (d + 2) (aux_param_t t)) = m at slope_eq_lambda ⊢
  delta aux_d1n2 aux_32ndt complexity_base_n delta_n_linear_bound aux_param_d_t aux_param_t
  apply D.growth_bound_monotonicity.tower_bound_def_polynomial_tower_bound_algebra.mono
  case h =>
    repeat' with_reducible first
        | assumption | apply D.growth_bound_monotonicity.Poly.add | apply D.growth_bound_monotonicity.Poly.mul | apply D.growth_bound_monotonicity.Poly.sub_2
        | apply D.growth_bound_monotonicity.Poly.pow | apply D.growth_bound_monotonicity.tower_bound_def_polynomial_tower_bound_algebra.add | apply D.growth_bound_monotonicity.tower_bound_def_polynomial_tower_bound_algebra.mul | apply D.growth_bound_monotonicity.tower_bound_def_polynomial_tower_bound_algebra.sub_2
        | apply D.growth_bound_monotonicity.tower_bound_def_polynomial_tower_bound_algebra.pow | apply D.growth_bound_monotonicity.Poly.poly_implies_tower_bound
        | exact D.growth_bound_monotonicity.Poly.const 1 (by decide) | exact D.growth_bound_monotonicity.Poly.const 3 (by decide)
        | exact D.growth_bound_monotonicity.Poly.const 5 (by decide)
  decide

theorem tower_bound_satisfies_property_diophantine_approximation_bounds_3 : computable_irrationality_measure tower_bound_explicit_diophantine_approximation_bounds_3 :=
  bound_monotonicity_diophantine_approximation_bounds_3 (fun d t _ => bounded_by_tower d t) (transformed_sequence_five_properties tower_double_exp_bound.tower_bound_satisfies_finite_type_property_tower_double_exp_bound).2.2.2.1

end bounded_height_framework.diophantine_approximation_bounds_2
