import Proofs.trinomial_root_bounds

noncomputable section

open NumberField Module Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.adelic_transcendence_setup
open adelic_structure

namespace root_magnitude_inequality

theorem coeff_two_e_of_polynomial (e : ℕ) (he : 0 < e) (t : ℂ) : (auxiliary_complex_polynomial e t).coeff (2 * e) = -(t / 2 + 1 / (2 * t)) := by
  have h1 : (X * (X ^ 2 - 1) ^ e : ℂ[X]).coeff (2 * e) = 0 := by
    have h : ((X ^ 2 - 1) ^ e : ℂ[X]) = expand ℂ 2 ((X - 1) ^ e) := by simp
    rw [show 2 * e = 2 * e - 1 + 1 by omega, coeff_X_mul, h, coeff_expand two_pos, ite_eq_right (by omega)]
  have h2 : ∀ c : ℂ, ((X + C c) ^ (2 * e)).coeff (2 * e) = 1 := fun c => by simp [coeff_X_add_C_pow]
  have h3 := h2 1
  have h4 := h2 (-1)
  rw [C_neg, ← sub_eq_add_neg, C_1] at h4
  rw [C_1] at h3
  rw [auxiliary_complex_polynomial, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, h1, h3, h4]
  ring

theorem eval_zero_of_polynomial (e : ℕ) (t : ℂ) : (auxiliary_complex_polynomial e t).eval 0 = -(t / 2 + 1 / (2 * t)) := by
  simp only [auxiliary_complex_polynomial, eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_one, pow_mul]
  ring

theorem norm_bound_complex_expression {t : ℝ} (ht : 1 ≤ t) :
    t / 2 ≤ ‖-((t : ℂ) / 2 + 1 / (2 * t))‖ ∧ ‖-((t : ℂ) / 2 + 1 / (2 * t))‖ ≤ t := by
  have h : (t : ℂ) / 2 + 1 / (2 * t) = (t / 2 + 1 / (2 * t) : ℝ) := by push_cast; rfl
  have h1 : 1 / (2 * t) ≤ t / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h2 : 0 ≤ 1 / (2 * t) := by positivity
  rw [norm_neg, h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  constructor <;> linarith

end root_magnitude_inequality

theorem main_theorem_schannuel_implication_chain : root_magnitude_inequality := by
  intro e he
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ((2 * e + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have moller_column_decomposition : 1 ≤ d := by rw [hd]; exact_mod_cast Nat.le_add_left 1 _
  refine ⟨16 * d ^ 2, by nlinarith, fun t w ht hw => ?_⟩
  have height_eq_one_when_in_ring : 4 * d ≤ t := by nlinarith
  obtain ⟨ideal_restriction_norm_bound, bound_monotone_exponent⟩ := root_magnitude_inequality.norm_bound_complex_expression (t := t) (by linarith)
  have hsum : ‖-((t : ℂ) / 2 + 1 / (2 * t))‖ = ‖∑ i, w i‖ := by
    have := prod_X_sub_C_coeff_card_pred Finset.univ w (by simp)
    rw [← hw, Finset.card_fin, Nat.add_sub_cancel, root_magnitude_inequality.coeff_two_e_of_polynomial e he] at this
    rw [this, norm_neg]
  have H_product_rule : ‖-((t : ℂ) / 2 + 1 / (2 * t))‖ = ∏ i, ‖w i‖ := by
    rw [← root_magnitude_inequality.eval_zero_of_polynomial e, hw, eval_prod, norm_prod]
    simp
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖w i‖) Finset.univ_nonempty
  have hM : t / 2 ≤ d * ‖w i‖ := by
    refine (ideal_restriction_norm_bound.trans (hsum ▸ norm_sum_le _ _)).trans ((Finset.sum_le_card_nsmul _ _ _ hi).trans_eq ?_)
    rw [Finset.card_fin, nsmul_eq_mul, hd]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [H_product_rule, Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])] at ideal_restriction_norm_bound
    linarith
  by_contra! hcon
  have hti : t ≤ 16 * d ^ 2 * ‖w i‖ := by nlinarith [norm_nonneg (w i)]
  have hN : 4 * d ≤ ‖w i‖ / 2 := by
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < d)
    nlinarith
  have h1 : (‖w i‖ / 2) ^ (2 * e + 1) ≤ t := by
    rw [← Fin.prod_const]
    exact (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => by linarith [hcon i j hti]).trans (H_product_rule ▸ bound_monotone_exponent)
  have h2 : (‖w i‖ / 2) ^ 3 ≤ t := (pow_le_pow_right₀ (by linarith) (by omega)).trans h1
  have h3 : 4 * d * (4 * d) * (‖w i‖ / 2) ≤ (‖w i‖ / 2) ^ 3 := by
    rw [pow_succ, sq]
    gcongr
  nlinarith

end bounded_height_framework.height_bound_conjectures_2.adelic_transcendence_setup
