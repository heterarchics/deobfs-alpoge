import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.height_bound_lift

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding adelic_structure
open NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding adelic_structure

namespace growth_function_iteration_bounds

theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F}
    (hx : bounded_algebraic_dependence e t) : bounded_algebraic_dependence e' t := by
  obtain ⟨H, h0, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, h0, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, h3⟩

theorem growth_function_lower_bound_growth_function_iteration_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 4 * b + 3 ≤ G b := by
  have h1 := hG.2 b
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

theorem le_iterate_self {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((growth_function_lower_bound_growth_function_iteration_bounds hG _).trans' (by omega))

theorem iterate_monotone_in_argument {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (le_iterate_self hG k b)

theorem rational_inequality_bound_growth_function_iteration_bounds (g s : ℕ) (hs : 4 * g + 3 ≤ s) :
    1 ≤ (1 + 1 / ((g : ℝ) + 1)) * (1 - 2 / ((s : ℝ) + 1)) := by
  have hs' : (4 * g + 3 : ℝ) ≤ s := by exact_mod_cast hs
  have ha : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have e : (1 + 1 / ((g : ℝ) + 1)) * (1 - 2 / ((s : ℝ) + 1)) =
      (((g : ℝ) + 2) * ((s : ℝ) - 1)) / (((g : ℝ) + 1) * ((s : ℝ) + 1)) := by
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity)]
  have hg0 : (0 : ℝ) ≤ g := by positivity
  nlinarith

end growth_function_iteration_bounds

theorem growth_function_iteration_bounds : consequence_variant_two := by
  intro tensor_add_subgroup_closure norm G G₁ G' hG hlift hdesc bounded_integral_power_and_root g d main_theorem_assembly_3 F _ _ y hy
  have hr0 : 0 < finrank ℚ F := Module.finrank_pos
  have hr : (1 : ℝ) ≤ (finrank ℚ F : ℝ) := by exact_mod_cast hr0
  have finrank_pos_7 : (0 : ℝ) < (finrank ℚ F : ℝ) := by linarith
  have hL : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h1
  have hP : 0 ≤ sum_log_abs_norm_places (minimal_difference_places y) := (tensor_add_subgroup_closure.1 F (minimal_difference_places y) (minimal_difference_places y)).1
  have ht : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have := Real.log_nonneg hr
    linarith
  have hε : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
  have epsilon_minus_one_mem : 1 / ((g : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ g := by positivity
    linarith
  have hB0 : (0 : ℝ) ≤ (G' g : ℝ) := by positivity
  have frame_derivative_formula : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ (G' g : ℝ) :=
    Real.one_le_rpow ht hB0
  have hA : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) :=
    div_nonneg hL finrank_pos_7.le
  rcases norm F d y hy with h0 | ⟨d', y', rfl, hy', k_nonneg, h_coeff_eq_15, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hdiff⟩
  · rw [h0, zero_div]
    refine add_nonneg (mul_nonneg (by linarith) (div_nonneg hP finrank_pos_7.le)) (mul_nonneg hB0 ?_)
    linarith
  obtain ⟨s, X, hs, hsG, weighted_monomial_function, hspec, h_extra_60⟩ := hdesc (4 * g + 3) d' F y' (by omega) hy' k_nonneg h_coeff_eq_15
  have h_q_2 : G s ≤ G^[9] s := growth_function_iteration_bounds.iterate_monotone_in_argument hG (i := 1) (by norm_num) s
  rcases bounded_integral_power_and_root s d' X weighted_monomial_function F y' hy' hspec with hE | hineq
  · exact absurd (growth_function_iteration_bounds.eval_vanishes_monotone h_q_2 hE) h_extra_60
  simp only [] at hineq
  rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat] at hineq
  have hG₁ := hlift.1
  have logHeight_nat_bound : 2 * G s + 1 ≤ G' g := by
    have a1 : G s ≤ G₁ (4 * g + 3) := h_q_2.trans hsG
    have a2 : G₁ (4 * g + 3) ≤ G₁ (G₁ g) :=
      hG₁.1 (growth_function_iteration_bounds.growth_function_lower_bound_growth_function_iteration_bounds hG₁ g)
    have a3 : 2 * G₁ (G₁ g) + 1 ≤ G₁ (G₁ (G₁ g)) := by
      have := growth_function_iteration_bounds.growth_function_lower_bound_growth_function_iteration_bounds hG₁ (G₁ (G₁ g))
      omega
    have a_le_t_minus_invR_times_J_with_Q : G₁^[3] g ≤ G₁^[99] g := growth_function_iteration_bounds.iterate_monotone_in_argument hG₁ (by norm_num) g
    have ackermann_bound_by_A := hlift.2 g
    have iterate_ack_four_le_ack_six : G₁^[3] g = G₁ (G₁ (G₁ g)) := rfl
    omega
  have g_cubed_bound : 2 * (G s : ℝ) + 1 ≤ (G' g : ℝ) := by exact_mod_cast logHeight_nat_bound
  have h_g_nonneg_2 : (0 : ℝ) ≤ (G s : ℝ) := by positivity
  have hu1 : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ (G s) := one_le_pow₀ ht
  have huv : (1 + Real.log (finrank ℚ F)) ^ (G s) ≤
      (1 + Real.log (finrank ℚ F)) ^ (G' g : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ logHeight y' / (finrank ℚ F : ℝ) := div_nonneg (logHeight_nonneg y') finrank_pos_7.le
  have v_le_bound_expr := growth_function_iteration_bounds.rational_inequality_bound_growth_function_iteration_bounds g s hs
  have hc0 : 0 ≤ 1 - 2 / ((s : ℝ) + 1) := by
    have : (4 * g + 3 : ℝ) ≤ s := by exact_mod_cast hs
    rw [sub_nonneg, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ g := by positivity
    linarith
  have hd : pairwise_difference_log_height y / (finrank ℚ F : ℝ) ≤ logHeight y' / (finrank ℚ F : ℝ) + 1 := by
    rw [div_add_one finrank_pos_7.ne', div_le_div_iff_of_pos_right finrank_pos_7]
    exact hdiff
  set h := logHeight y' / (finrank ℚ F : ℝ)
  set Q := sum_log_abs_norm_places (minimal_difference_places y) / (finrank ℚ F : ℝ)
  set A := Real.log |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ)
  set u := (1 + Real.log (finrank ℚ F)) ^ (G s)
  set v := (1 + Real.log (finrank ℚ F)) ^ (G' g : ℝ)
  set ε := 1 / ((g : ℝ) + 1)
  set c := 1 - 2 / ((s : ℝ) + 1)
  have hQ : 0 ≤ Q := div_nonneg hP finrank_pos_7.le
  have h_e_eq_zero : 0 ≤ (G s : ℝ) * (A + u) := mul_nonneg h_g_nonneg_2 (by linarith)
  have h1 : h ≤ (1 + ε) * (Q + (G s : ℝ) * (A + u)) := by
    calc h ≤ h * ((1 + ε) * c) := le_mul_of_one_le_right height_bound_with_discriminant_height_and_lattice_definitions v_le_bound_expr
      _ = (1 + ε) * (c * h) := by ring
      _ ≤ (1 + ε) * (Q + (G s : ℝ) * (A + u)) :=
          mul_le_mul_of_nonneg_left hineq (by linarith)
  have h2 : (1 + ε) * ((G s : ℝ) * (A + u)) + 1 ≤ (G' g : ℝ) * (A + v) := by
    have exponential_size_bound : (1 + ε) * ((G s : ℝ) * (A + u)) ≤ 2 * ((G s : ℝ) * (A + v)) := by
      apply mul_le_mul (by linarith) _ h_e_eq_zero (by norm_num)
      exact mul_le_mul_of_nonneg_left (by linarith) h_g_nonneg_2
    have product_le_exponential : (2 * (G s : ℝ) + 1) * (A + v) ≤ (G' g : ℝ) * (A + v) :=
      mul_le_mul_of_nonneg_right g_cubed_bound (by linarith)
    nlinarith
  calc pairwise_difference_log_height y / (finrank ℚ F : ℝ) ≤ h + 1 := hd
    _ ≤ (1 + ε) * (Q + (G s : ℝ) * (A + u)) + 1 := by linarith
    _ = (1 + ε) * Q + ((1 + ε) * ((G s : ℝ) * (A + u)) + 1) := by ring
    _ ≤ (1 + ε) * Q + (G' g : ℝ) * (A + v) := by linarith

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
