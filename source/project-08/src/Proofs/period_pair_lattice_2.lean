module
public import Proofs.periodic_auxiliary_bounds

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem

open diophantine_approximation_height_bounds Real Matrix
open scoped Classical

namespace main_hypothesis_bundle_set_c

lemma is_linear_in_first_argument {p N : ℕ} [NeZero p] (G G' : (Fin 2 → ZMod p) → ℂ → ℂ)
    (c : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (b : Fin N → ℂ) (t s : ℂ) :
    bilinear_combination_of_functions G G' (∑ k, b k • c k) t s = ∑ k, b k * bilinear_combination_of_functions G G' (c k) t s := by
  unfold bilinear_combination_of_functions
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  ring

lemma period_pair_omega1_nonzero_period_pair_linearity_and_shift (Λ : PeriodPair) : 0 < ‖Λ.ω₁‖ := by
  have h := Λ.indep.ne_zero 0
  simp only [Matrix.cons_val_zero] at h
  exact norm_pos_iff.mpr h

lemma half_period_shift_not_in_lattice (scalar_point_eq_zero : lattice_avoidance_condition) (p : ℕ) [NeZero p] (Λ : PeriodPair) (hp : Odd p)
    (hΛ : good_basis_structure_valuation_transcendence_main Λ) (i : Fin 2) (a : Fin 2 → ZMod p) :
    (![Λ.ω₁ / 2, Λ.ω₂ / 2] : Fin 2 → ℂ) i + lattice_point_from_zmod_pair Λ a ∉ Λ.lattice := by
  have h := scalar_point_eq_zero p Λ i 0 a hp hΛ (by simp)
  fin_cases i <;> simpa using h

end main_hypothesis_bundle_set_c

open main_hypothesis_bundle_set_c in
theorem main_theorem_period_pair_main_theorem : main_hypothesis_bundle_set_c := by
  intro height_with_unity_prepended hAn scalar_point_eq_zero mid_bound hCS h_root_intro h_3 h_arg p _ Λ N T l c hp3 hl hΛ h_ratio_in_oval hω intertwining_structured_decomposition_partition_3 hT h_cd_positive hN h_degree_le_n hper hc sieve_nonzero_cond
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have l_ne_one : (1 : ℝ) ≤ l := by linarith [show (1 : ℝ) ≤ 10 ^ 8 by norm_num]
  have h_extra_bound : l ≤ l ^ 7 := le_self_pow₀ l_ne_one (by norm_num)
  obtain ⟨S, G, hG⟩ := h_arg p Λ l (l ^ 7) Λ.ω₁ hodd hΛ (by linarith) h_extra_bound h_ratio_in_oval (Or.inl rfl)
  obtain ⟨S', G', hG'⟩ := h_arg p Λ l (l ^ 7) Λ.ω₂ hodd hΛ (by linarith) h_extra_bound h_ratio_in_oval (Or.inr rfl)
  have hC : auxiliary_function_conditions Λ p l (l ^ 7) Λ.ω₁ S G := hG
  have hC' : auxiliary_function_conditions Λ p l (l ^ 7) Λ.ω₂ S' G' := hG'
  have hY : (0 : ℝ) ≤ l ^ 7 := by positivity
  have hw := period_pair_omega1_nonzero_period_pair_linearity_and_shift Λ
  set M := error_bound_expression_period_pair_main_theorem p N T l ‖Λ.ω₁‖ with hM
  set ε := Real.exp (-(3 * l ^ 2 * T)) with hε
  set K := (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * (l ^ 7) ^ 2) with hK
  let u : Fin (frequency_count l T) × Fin (2 * T) → Fin N → ℂ := fun nat_log_eval k =>
    bilinear_combination_of_functions G G' (c k) ((nat_log_eval.1 : ℕ) / frequency_count l T)
      (Real.exp (-l ^ 2) * Complex.exp (2 * π * Complex.I * (nat_log_eval.2 : ℕ) / (2 * T : ℕ)))
  have hu : ∀ nat_log_eval k, ‖u nat_log_eval k‖ ≤ p ^ 4 * Real.exp l * K ^ 2 := by
    intro nat_log_eval k
    have hs : ‖(Real.exp (-l ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * (nat_log_eval.2 : ℕ) / (2 * T : ℕ))‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_exp]
      have h1 : (2 * π * Complex.I * ((nat_log_eval.2 : ℕ) : ℂ) / ((2 * T : ℕ) : ℂ)).re = 0 := by
        rw [Complex.div_re]; simp
      rw [h1, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg l])
    have ht : |(((nat_log_eval.1 : ℕ) : ℂ) / ((frequency_count l T : ℕ) : ℂ)).im| ≤ l ^ 7 := by
      rw [Complex.div_im]; simpa using hY
    exact ((hCS p Λ l (l ^ 7) (Real.exp l) S S' G G' (c k) hY hC hC' (hper k) (hc k)).2.2 _ _
      ht hs).2
  have hε0 : 0 < ε := Real.exp_pos _
  have epsilon_minus_one_mem : ε ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : (0 : ℝ) ≤ 3 * l ^ 2 * T := by positivity
    linarith)
  have hM1 : 1 ≤ M := by
    rw [hM, error_bound_expression_period_pair_main_theorem]
    have : (0 : ℝ) ≤ p ^ 4 * (N * 2 ^ T * Real.exp l) *
        ((p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * (l ^ 7) ^ 2)) ^ 2 := by positivity
    linarith
  have hsum : ∀ nat_log_eval, ((2 ^ T : ℕ) : ℝ) * ∑ k, ‖u nat_log_eval k‖ ≤ M := by
    intro nat_log_eval
    have h1 : ∑ k, ‖u nat_log_eval k‖ ≤ N * (p ^ 4 * Real.exp l * K ^ 2) := by
      calc ∑ k, ‖u nat_log_eval k‖ ≤ ∑ _k : Fin N, p ^ 4 * Real.exp l * K ^ 2 :=
            Finset.sum_le_sum fun k _ => hu nat_log_eval k
        _ = N * (p ^ 4 * Real.exp l * K ^ 2) := by simp
    have h2 : ((2 ^ T : ℕ) : ℝ) * (N * (p ^ 4 * Real.exp l * K ^ 2)) =
        p ^ 4 * (N * 2 ^ T * Real.exp l) * K ^ 2 := by push_cast; ring
    have h3 : (0 : ℝ) ≤ ((2 ^ T : ℕ) : ℝ) := by positivity
    rw [hM, error_bound_expression_period_pair_main_theorem, ← hK]
    nlinarith [mul_le_mul_of_nonneg_left h1 h3]
  have hcard : (5 * M / ε) ^ (2 * Fintype.card (Fin (frequency_count l T) × Fin (2 * T))) <
      (((2 ^ T : ℕ) : ℝ) + 1) ^ N := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact h_root_intro p N T l ‖Λ.ω₁‖ hp3 hl hw hω intertwining_structured_decomposition_partition_3 hT h_cd_positive hN h_degree_le_n
  obtain ⟨b, corollary_Q, h_b_dvd_h, hbu⟩ := mid_bound N (2 ^ T) _ u M ε hε0 (epsilon_minus_one_mem.trans hM1) hsum hcard
  refine ⟨b, corollary_Q, ?_⟩
  set c' := ∑ k, (b k : ℂ) • c k with hc'
  have h_ball_bound_2 : ∀ k, ‖(b k : ℂ)‖ ≤ 2 ^ T := by
    intro k
    have := h_b_dvd_h k
    rw [Complex.norm_intCast]
    exact_mod_cast this
  have h_periodic : ∀ m, c' (m + 1) = c' m := by
    intro m
    simp only [hc', Finset.sum_apply, Pi.smul_apply, hper]
  have c_prime_bound : ∀ m, ‖c' m‖ ≤ N * 2 ^ T * Real.exp l := by
    intro m
    simp only [hc', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ‖∑ k, (b k : ℂ) * c k m‖ ≤ ∑ k, ‖(b k : ℂ) * c k m‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin N, 2 ^ T * Real.exp l := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          exact mul_le_mul (h_ball_bound_2 k) (hc k m) (norm_nonneg _) (by positivity)
      _ = N * 2 ^ T * Real.exp l := by simp; ring
  have prime_avoid_divisibility : ∀ i < frequency_count l T, ∀ j < 2 * T, ‖bilinear_combination_of_functions G G' c' ((i : ℕ) / frequency_count l T)
      (Real.exp (-l ^ 2) * Complex.exp (2 * π * Complex.I * (j : ℕ) / (2 * T : ℕ)))‖ ≤ ε := by
    intro i hi j hj
    have := hbu (⟨i, hi⟩, ⟨j, hj⟩)
    rw [hc', is_linear_in_first_argument]
    exact this
  have h_frobenius_lifting := h_3 p Λ N T l S S' G G' c' hp3 hodd hl hΛ hω intertwining_structured_decomposition_partition_3 hT h_cd_positive hN hC hC' h_periodic c_prime_bound prime_avoid_divisibility
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ a ≤ T, ∀ k < T, directional_derivative_of_weierstrass_sum Λ c' ![1, (a : ℕ)] k = 0 := by
    intro a ha k hk
    rcases sieve_nonzero_cond b h_b_dvd_h a ha k hk with h | h
    · exact h
    · exact absurd (h_frobenius_lifting a ha k hk) (not_lt.mpr h)
  intro v k hk
  have hx : AnalyticAt ℂ (weierstrass_sum Λ c') ![Λ.ω₁ / 2, Λ.ω₂ / 2] :=
    hAn p Λ c' _ fun i a => half_period_shift_not_in_lattice scalar_point_eq_zero p Λ hodd hΛ i a
  exact height_with_unity_prepended (weierstrass_sum Λ c') ![Λ.ω₁ / 2, Λ.ω₂ / 2] k hx
    (fun a ha => house_zero_eq_zero_house_function_and_theta_polynomials a (by omega) k hk) v

end valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem
