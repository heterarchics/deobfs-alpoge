import Proofs.mv_poly_eval_bound
import Proofs.inflating_function_iterate

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.holomorphic_polydisc_bounds
open MvPolynomial tower_exp_and_integral_bounds

theorem rational_num_bound {t L R a : ℕ} (b : 1000 ≤ t) (r : R ≤ t) (n : a ≤ t) (l : L ≤ t) : t * ((1000 ^ R) ^ a * ((R + 1) * (L * t ^ R))) ≤ nat_poly_bound_growth_bound_predicates^[3] t := by
  have p := power_ge_self t
  have p' := power_ge_self (nat_poly_bound_growth_bound_predicates t)
  have e1 : (1000 ^ R) ^ a ≤ nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates t) := two_pow_q_leq_C ((two_pow_q_leq_C (by omega) (by omega)).trans le_self_add) (by omega)
  have e2 : t ^ R ≤ nat_poly_bound_growth_bound_predicates t := two_pow_q_leq_C (by omega) (by omega)
  refine le_trans ?_ (two_pow_q_leq_C (a := nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates t) + 2) (b := 5) le_rfl (by omega))
  rw [pow_succ', pow_succ', pow_succ', sq]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))))
theorem norm_product_bound_on_ball_via_growth {s a R : ℕ} {ζ : V s} {F} (o : good_growth_bound ζ F) (b : growth_param_conditions R) (n : a ≤ R) {f : V a → ℂ} (h : is_vanishing_on_set ζ R (subspace_data_structure 1000 a) f) {σ : ℤ} (u : σ * σ = 1)
    (d : DifferentiableOn ℂ (fun y => f y ^ σ) (subspace_data_structure 1000 a)) : ∀ y ∈ subspace_data_structure 900 a, ‖f y ^ σ‖ * ∏ j, ‖y j‖ ^ R ≤ (F^[2] R : ℕ) := fun y m => by
  obtain ⟨Q, z, q, e⟩ := h
  have r : R ≤ F R := o.infl_le_one_step R
  have r' : 1000 ≤ F R := le_trans (by decide) (le_trans b r)
  have c0 : s ≤ F R := o.infl_s_le_iterate 0 R
  have l := z.zeta_eval_triple (r.trans (power_ge_self _)) (by rw [Fintype.card_option, Fintype.card_fin]; nlinarith [sq_le_pow_three (F R)])
  obtain ⟨k, i, j⟩ := (optionEquivLeft ℂ _ Q).support.exists_max_image (fun i => σ * i)
    (Polynomial.support_nonempty.2 ((map_ne_zero_iff _ (optionEquivLeft ℂ _).injective).2 q))
  have c : (optionEquivLeft ℂ _ Q).support.card ≤ R + 1 := (Polynomial.card_supp_le_succ_natDegree _).trans
    (Nat.succ_le_succ ((natDegree_optionEquivLeft ℂ Q).trans_le ((degreeOf_le_totalDegree _ _).trans z.degree_2)))
  have p : F R ≤ nat_poly_bound_growth_bound_predicates^[2] (nat_poly_bound_growth_bound_predicates (F R)) := (power_ge_self (F R)).trans (subring_monotonicity (Nat.zero_le 2) (nat_poly_bound_growth_bound_predicates (F R)))
  refine (bounded_div_instance a _ _ ((R + 1 : ℕ) * ((nat_poly_bound_growth_bound_predicates^[2] (nat_poly_bound_growth_bound_predicates (F R)) : ℕ) * (F R : ℝ) ^ R)) (Polynomial.mem_support_iff.1 i) (l.compose_single k).degree_2
    (fun w => by rw [optionEquivLeft_coeff_coeff]; exact z.lo o) (Nat.cast_nonneg _) d (fun x m => (bool_flag_fin4 (n := fun i => σ * i)
      (c := fun i => eval x ((optionEquivLeft ℂ _ Q).coeff i)) i (fun l c => (j l (Finset.mem_of_mem_erase c)).lt_of_ne fun e =>
        Finset.ne_of_mem_erase c (Nat.cast_injective (R := ℤ) (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one u) e))) ?g1 fun i => (l.compose_single i).eval_norm_bound_p_adic_polynomial_bound_closure
          (Nat.one_le_cast.2 (show 1 ≤ F R by omega)) (fun i => (o.up.2 i).trans (Nat.cast_le.2 (o.f_i_nonzero 0 R)))
          fun i => (m i).2.le.trans (Nat.ofNat_le_cast.2 r')).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (by positivity))) y m).trans ?g2
  case g1 =>
    simp only [← zpow_mul, ← mul_assoc, u, one_mul, zpow_natCast]
    rw [← e x m, optionEquivLeft_elim_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  case g2 =>
    have := (Nat.mul_le_mul p (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p R))))).trans
      (rational_num_bound (r'.trans p) (r.trans p) ((n.trans r).trans p) le_rfl)
    replace this : _ ≤ F^[2] R := o.infl_bound_via (j := 6) (k := 1) b this
    exact_mod_cast this
theorem grow_function : step_two_norm_bound := fun _ _ _ _ o b _ n f d h => by
  simpa only [zpow_one] using norm_product_bound_on_ball_via_growth o b n h (mul_one 1) (by simpa only [zpow_one] using d.differentiableOn)
end fast_growing_bounds_algebraic.analytic_diophantine_approximation.holomorphic_polydisc_bounds
