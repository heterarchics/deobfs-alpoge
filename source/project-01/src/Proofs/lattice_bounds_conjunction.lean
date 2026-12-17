import Proofs.diophantine_good_parameters

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space

namespace swap_order_preserves_lift
variable {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n}
theorem main_conjunction_of_bounds (h : L.lifting_hypotheses) : L.U ^ 13 * L.ρ ≤ L.S.quadratic_fourier_condition ∧ (L.U : ℝ) ^ 45 * L.top ≤ L.S.data_structure_height_bounds_and_theta_series_approximation ∧ 16 * L.J ≤ L.μ₁ ∧
    (((L.U ^ 13 : ℕ) : ℝ) + 1) * error_term_polynomial L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) + (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) ^ 2 * constant_log_degree_bound A.F ≤
      (L.U ^ 13 : ℕ) * L.h ∧
    ∃ a : ℝ, ((L.U ^ 13).factorial : ℝ) ≤ Real.exp a ∧ a + L.x ≤ (L.U : ℝ) ^ 15 * L.x ∧ L.S.κ * (a + L.x) ≤ L.lift_scale_factor / 2 := by
  have un := linear_independence_descent.main_conjunction_of_bounds h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, ex, x1, h_mem_27⟩ := un.range
  obtain ⟨⟨u, -, -⟩, ⟨lam, -, k₂⟩, ⟨low, -⟩, entropy_bound_m, ⟨-, -, l₃, -⟩, -, ⟨sz, -, H1, -⟩, ⟨-, dl, data_structure_height_bounds_and_theta_series_approximation, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have subfield_containment_prop : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t := fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ subfield_containment_prop hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ subfield_containment_prop
  have galois_sum_bound : 1 ≤ L.J := x1.trans h_mem_27
  have lam_fst_eq_sum_smul : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have m_theorem : L.U ^ 13 * L.ρ ≤ L.S.quadratic_fourier_condition :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))).trans low
  refine ⟨m_theorem, le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ subfield_containment_prop (by norm_num)) (h0.trans hT)) data_structure_height_bounds_and_theta_series_approximation, ?_, ?_,
    (L.U : ℝ) ^ 13 * L.x, ?_, ?_, ?_⟩
  · linarith [w (zero_le_one.trans galois_sum_bound) (show 0 < 15 by norm_num),
      mul_le_mul_of_nonneg_left (le_self_pow₀ galois_sum_bound two_ne_zero) (zero_le_one.trans (one 15))]
  · have h_fourier_cond : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.quadratic_fourier_condition := by exact_mod_cast m_theorem
    have sigma_tendsto_at_top : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=      one_le_mul_of_one_le_of_one_le (one 9) lam_fst_eq_sum_smul
    have product_triple_le : (1 : ℝ) ≤ L.ρ := sigma_tendsto_at_top.trans (Nat.le_ceil _)
    have rho_eq_s_on_G2 : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
    have good_pair_condition_algebraic_independence_heights_3 : (1 : ℝ) ≤ L.S.quadratic_fourier_condition := by exact_mod_cast L.S.one_le
    have c0 := L.S.f_is_additive.nonneg
    have term : ∀ {a : ℝ}, a ≤ 2 * ((L.U : ℝ) ^ 26 * L.S.quadratic_fourier_condition) → L.S.c₀ * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * a ≤
        2 * ((L.U : ℝ) ^ 26 * (L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3)) := fun ha =>
      ((mul_le_mul_of_nonneg_left ha (by positivity)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h_fourier_cond 2) c0) (by positivity))).trans_eq (by ring)
    have t₁ := term (a := (L.U : ℝ) ^ 13 * Real.log (2 * (L.U : ℝ) ^ 13)) ((mul_le_mul_of_nonneg_left
      (Real.log_le_self (by positivity)) (by positivity)).trans (by
        linarith [le_mul_of_one_le_right (show 0 ≤ (L.U : ℝ) ^ 26 by positivity) good_pair_condition_algebraic_independence_heights_3]))
    have t₂ := term (a := Real.log (2 * (L.U : ℝ) ^ 13 * L.ρ)) ((Real.log_le_self (by positivity)).trans (by
      linarith [le_mul_of_one_le_left (zero_le_one.trans good_pair_condition_algebraic_independence_heights_3) (one 26)]))
    have t₃ := w (show 0 ≤ L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3 by positivity) (show 26 < 60 by norm_num)
    have left_kernel_of_one_minus_eps : L.J ≤ L.h := by
      rw [auxiliary_structure_sieve_bilinear_intersection_axioms.h, le_div_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ subfield_containment_prop (show 3 ≤ 30 by norm_num)).trans lam).trans
        (le_self_pow₀ lam_fst_eq_sum_smul two_ne_zero)) (by linarith)
    have err : error_term_polynomial L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ L.h / 4 := by
      rw [error_term_polynomial]
      push_cast
      linarith
    have b₂ : L.H ≤ L.J / (8 * (L.U : ℝ) ^ 34) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [w (zero_le_one.trans H1) (show 34 < 36 by norm_num), mul_nonneg (zero_le_one.trans (one 36))
        (zero_le_one.trans x1), mul_nonneg (zero_le_one.trans (one 34)) (zero_le_one.trans H1)]
    have t₄ : ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * constant_log_degree_bound A.F ≤ (L.U : ℝ) ^ 13 * L.h / 2 := by
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left rho_eq_s_on_G2 (by positivity)) 2) (by positivity))).trans_eq ?_
      rw [auxiliary_structure_sieve_bilinear_intersection_axioms.h]
      field_simp
      ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left err (show 0 ≤ (L.U : ℝ) ^ 13 + 1 by positivity), le_mul_of_one_le_left h0 (one 13)]
  · rw [← Nat.cast_pow, Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast Nat.factorial_le_pow _) (pow_le_pow_left₀ (by positivity) ex _)
  · linarith [w (zero_le_one.trans x1) (show 13 < 15 by norm_num), le_mul_of_one_le_left (zero_le_one.trans x1) (one 13)]
  · have a : (L.U : ℝ) ^ 13 * L.x + L.x ≤ L.J / L.U := by
      rw [le_div_iff₀ (by positivity)]
      have b := w (zero_le_one.trans x1) (show 1 < 36 by norm_num)
      rw [pow_one] at b
      linarith [w (zero_le_one.trans x1) (show 14 < 36 by norm_num),
        mul_nonneg (zero_le_one.trans (one 36)) (zero_le_one.trans H1)]
    exact (mul_le_mul (show _ ≤ (L.S.lam : ℝ) ^ 2 / 2 by linarith [sq_nonneg (L.S.lam : ℝ)]) a (by positivity)
      (by positivity)).trans_eq (by rw [auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor]; ring)
end swap_order_preserves_lift

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
