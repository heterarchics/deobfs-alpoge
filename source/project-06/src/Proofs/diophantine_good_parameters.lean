import Proofs.sieve_bilinear_implication_chain

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space

namespace shift_by_integer_preserves_lift
variable {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n}
structure parameter_constraints_germ_weight_and_complexity_bounds (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n) (K k : ℕ) : Prop where
  weight : (k : ℝ) = 2 + K / 2 ∧ k ≤ K + 2 ∧ K + 2 ≤ L.U ^ 13 ∧ 4 ≤ L.ρ
  range : (K + 2) * L.ρ ≤ L.S.quadratic_fourier_condition ∧ 2 * ((K + 2 : ℕ) : ℝ) ≤ Real.exp L.x ∧ (L.U : ℝ) ^ 13 ≤ Real.exp L.x ∧ 1 ≤ L.x ∧ L.x ≤ L.J
  normalized_squared_norm : 2 * L.N * Real.exp (n * L.S.linear_poly_t - L.x) ≤ L.π
  height : 0 ≤ L.h ∧ 0 ≤ L.lift_scale_factor ∧ L.h ≤ L.top ∧ (∀ D c : ℝ, 4 * |D| ≤ L.U * L.J → c ≤ L.U → L.S.κ * D + c * L.lift_scale_factor + c * L.h ≤ L.top) ∧
    (((K + 2 : ℕ) : ℝ) + 1) * error_term_polynomial L.S.c₀ (K + 2) L.ρ (K + 2) + (((K + 2 : ℕ) : ℝ) * L.ρ) ^ 2 * constant_log_degree_bound A.F ≤ L.h ∧
    k * L.top + error_term_bound_sieve_bilinear_intersection_axioms L.S.c₀ (K + 2) L.ρ (K + 2) ≤ (L.U : ℝ) ^ 14 * L.top ∧
    k * ((L.U : ℝ) ^ 32 * L.top) ≤ L.S.hensel_lift_main ∧ 4 * L.top ≤ (L.U : ℝ) ^ 32 * L.top
  sieve_constant : 2 * (2 * ((K + 2 : ℕ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top)) / L.S.η + ((K + 2 : ℕ) * (2 * (5 * L.J)) + 2 * L.J) ≤ L.μ₁ ∧
    4 * L.J ≤ L.μ₁ ∧ L.S.sieve_constant ≤ L.μ₁ ∧ 2 * (L.U * L.μ₁) < L.S.card
  valuation_subring_triple_property : 1 ≤ L.ε ∧ 4 * ((K + 2 : ℕ) * L.ρ) * L.S.η ≤ 1 ∧ 1 + 2 * (K + 2) + √(2 * (L.U * L.S.κ)) ≤ k * (L.ε / 2)
  norm : ∀ r : ℝ, 0 ≤ r → L.S.κ ≤ r ^ 2 → r ^ 2 ≤ L.U * L.S.κ → 2 * (L.U * L.ε) ≤ r ∧ r + L.U * L.ε ≤ L.U * L.S.lam ∧
    (L.S.lam : ℝ) ^ 2 / L.U ≤ r ^ 2 ∧ 2 * L.J * (2 * r ^ 2) ≤ 2 * L.top
  small : K * (L.U * L.ε) ^ 2 + L.U * L.S.lam * (20 * (L.U * L.ε)) + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 ≤
    (L.S.lam : ℝ) ^ 2 / L.U / 10 ∧ 4 * ((K : ℝ) + 2) + 1 ≤ L.U * L.ε

set_option maxHeartbeats 1000000 in
theorem lattice_bounds_conjunction (h : L.lifting_hypotheses) : parameter_constraints_germ_weight_and_complexity_bounds L (8 * L.U ^ 6) (2 + 4 * L.U ^ 6) := by
  obtain ⟨⟨u, -, -⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, -⟩, entropy_bound_m, ⟨l₁, l₂, l₃, l₄⟩, ⟨-, -, pr, -⟩, ⟨sz, -, H1, x⟩, ⟨-, dl, hensel_lift_main, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have independent_set_extension_defect_element : (1 : ℝ) ≤ L.U := by linarith
  have power_2 : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ independent_set_extension_defect_element hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ independent_set_extension_defect_element
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 6 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 6 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 6 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 6 := by push_cast; ring
  have eval2_hom_from_base : ((2 + 4 * L.U ^ 6 : ℕ) : ℝ) = 2 + 4 * (L.U : ℝ) ^ 6 := by push_cast; ring
  have stabilizer_axioms : 4 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 7 := by linarith [power_2 (show 6 < 7 by norm_num), one 6]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 6]
  have mU : ∀ {i : ℕ}, 7 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (stabilizer_axioms.trans (pow_le_pow_right₀ independent_set_extension_defect_element hi))
  have existence_algebraic_additive_map : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have lam_fst_eq_sum_smul : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have HJ : (L.U : ℝ) ^ 36 * L.H ≤ L.J := le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) sz
  have h_mem_13 : L.x ≤ L.J := le_trans (le_trans (by linarith) (le_mul_of_one_le_left (by linarith) (one 36))) sz
  have analytic_function_properties : 1 ≤ L.J := by linarith
  have subfield_contains_elliptic_data : m * L.ρ ≤ L.S.quadratic_fourier_condition := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have h_fourier_cond : (m : ℝ) * L.ρ ≤ L.S.quadratic_fourier_condition := by exact_mod_cast subfield_contains_elliptic_data
  have sigma_tendsto_at_top : (100 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=
    le_trans (by linarith [power_2 (show 0 < 9 by norm_num)]) (le_mul_of_one_le_right (by positivity) lam_fst_eq_sum_smul)
  have h_rho_property : (4 : ℝ) ≤ L.ρ := le_trans (by linarith) (Nat.le_ceil _)
  have rho_eq_s_on_G2 : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have local_term_lattice_bound : (1 : ℝ) ≤ L.S.quadratic_fourier_condition := by exact_mod_cast L.S.one_le
  have c0 := L.S.f_is_additive.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.quadratic_fourier_condition : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h_fourier_cond 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.quadratic_fourier_condition → L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have schwarz_form_and_metric_smoothness : 0 ≤ L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3 := by positivity
  have log_cubed_bound : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have sub_scaled : (1 : ℝ) ≤ m * L.ρ := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have left_kernel_of_one_minus_eps : L.J ≤ L.h := by
    rw [auxiliary_structure_sieve_bilinear_intersection_axioms.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ independent_set_extension_defect_element (show 3 ≤ 30 by norm_num)).trans lam).trans
      (le_self_pow₀ lam_fst_eq_sum_smul two_ne_zero)) (by linarith)
  have h0 : 0 ≤ L.h := by linarith
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [auxiliary_structure_sieve_bilinear_intersection_axioms.top, auxiliary_structure_sieve_bilinear_intersection_axioms.h]; field_simp
  have lift_scale_factor : L.lift_scale_factor = (L.U : ℝ) ^ 2 * L.h := by rw [auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor, auxiliary_structure_sieve_bilinear_intersection_axioms.h]; field_simp
  have hT : L.h ≤ L.top := top ▸ le_mul_of_one_le_left h0 (one 4)
  have valuation_subring_integral : 0 ≤ L.top := h0.trans hT
  have h_lattice_bound : (L.U : ℝ) ^ 15 * L.J ≤ L.μ₁ :=
    le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ analytic_function_properties two_ne_zero) (by positivity)) l₃
  have mu_is_nonzero : 0 ≤ L.μ₁ := le_trans (by positivity) h_lattice_bound
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have h_lam_eq_2 : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, auxiliary_structure_sieve_bilinear_intersection_axioms.ε]; field_simp
  have h_u_pow_25_le_eps : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← h_lam_eq_2, ← pow_add]; exact lam) (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  have ex : (L.U : ℝ) ^ 13 ≤ Real.exp L.x := by
    refine le_trans ?_ ((Real.pow_div_factorial_le_exp L.U (by positivity) 33).trans (Real.exp_le_exp.2 x))
    rw [le_div_iff₀ (by positivity), show 33 = 13 + 20 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num [Nat.factorial]) (pow_le_pow_left₀ (by norm_num) U 20))
      (by positivity)
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t := fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (power_2 hij) t0)
  have h_eps_le_l_eps : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le independent_set_extension_defect_element
  refine ⟨⟨by rw [eval2_hom_from_base, eK]; ring, by omega, hm ▸ mU (by norm_num), by exact_mod_cast h_rho_property⟩,
    ⟨hm ▸ subfield_contains_elliptic_data, ?_, ex, by linarith, h_mem_13⟩, ?_, ⟨h0, lift_scale_factor ▸ by positivity, hT, fun D c hD hc => ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨hε ▸ by linarith [one 25], ?_, ?_⟩, fun r poly_f r₁ r₂ => ?_, ?_, ?_⟩
  · rw [← hm]
    linarith [pow_le_pow_right₀ independent_set_extension_defect_element (show 7 ≤ 13 by norm_num)]
  · exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [power_2 (show 0 < 20 by norm_num)])
      (Nat.cast_nonneg _)) (Real.exp_pos _).le) pr
  · have a₁ : L.S.κ * D ≤ L.top / 10 := ((mul_le_mul_of_nonneg_left (le_abs_self D) L.S.kappa_nonneg).trans
      (mul_le_mul k₂ (show |D| ≤ L.U * L.J / 4 by linarith) (abs_nonneg _) (by positivity))).trans_eq
      (by rw [auxiliary_structure_sieve_bilinear_intersection_axioms.top]; ring)
    have a₂ : c * L.lift_scale_factor ≤ (L.U : ℝ) ^ 3 * L.h :=
      (mul_le_mul_of_nonneg_right hc (lift_scale_factor ▸ by positivity)).trans_eq (by rw [lift_scale_factor]; ring)
    have a₃ : c * L.h ≤ (L.U : ℝ) ^ 1 * L.h := mul_le_mul_of_nonneg_right (by rwa [pow_one]) h0
    linarith [w h0 (show 3 < 4 by norm_num), w h0 (show 1 < 4 by norm_num)]
  · rw [← hm, error_term_polynomial]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 14) (mul_nonneg (by linarith) (log_cubed_bound (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) local_term_lattice_bound)
      rw [show 14 = 7 + 7 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((log_cubed_bound (by linarith)).2.trans (by linarith)) (log_cubed_bound (by linarith)).1 (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 14) (log_cubed_bound (by linarith)).1 ((log_cubed_bound (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [power_2 (show 0 < 14 by norm_num)]) h_fourier_cond (by positivity) (by positivity)))
    have t₃ := w schwarz_form_and_metric_smoothness (show 21 < 60 by norm_num)
    have t₄ : ((m : ℝ) * L.ρ) ^ 2 * constant_log_degree_bound A.F ≤ L.h / 2 := by
      have b₁ : (m : ℝ) * L.ρ ≤ (L.U : ℝ) ^ 7 / 4 * (2 * ((L.U : ℝ) ^ 9 * L.S.lam)) :=
        mul_le_mul (by linarith) rho_eq_s_on_G2 (by positivity) (by positivity)
      have b₂ : L.H ≤ L.J / (L.U : ℝ) ^ 35 := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ independent_set_extension_defect_element (by norm_num)) (by linarith)) HJ
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) b₁ 2) (by positivity))).trans (le_trans (le_of_eq ?_) (show L.h / 4 ≤ _ by linarith))
      rw [auxiliary_structure_sieve_bilinear_intersection_axioms.h]
      field_simp
      ring
    refine (add_le_add ?_ t₄).trans_eq (add_halves L.h)
    calc _ ≤ (L.U : ℝ) ^ 7 * (2 * ((L.U : ℝ) ^ 14 * (L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left (show _ ≤ 2 * ((L.U : ℝ) ^ 14 * (L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 21 * (L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3)) := by ring
      _ ≤ L.h / 2 := by linarith
  · rw [← hm, error_term_bound_sieve_bilinear_intersection_axioms, eval2_hom_from_base]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) sub_scaled
    have t := term (i := 60) (log_cubed_bound one').1 ((log_cubed_bound one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ independent_set_extension_defect_element (show 7 ≤ 60 by norm_num)]) h_fourier_cond (by positivity) (by positivity)))
    have := mul_le_mul_of_nonneg_right (show 2 + 4 * (L.U : ℝ) ^ 6 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [power_2 (show 6 < 14 by norm_num), one 6]) valuation_subring_integral
    linarith
  · rw [eval2_hom_from_base]
    refine le_trans ((mul_le_mul_of_nonneg_right (show _ ≤ (L.U : ℝ) ^ 18 by
      linarith [power_2 (show 6 < 18 by norm_num), one 6]) (by positivity)).trans_eq (by ring)) hensel_lift_main
  · exact mul_le_mul_of_nonneg_right (by linarith [power_2 (show 0 < 32 by norm_num)]) valuation_subring_integral
  · rw [← hm]
    have a₁ := mul_le_mul_of_nonneg_right h_fourier_cond (div_nonneg (show 0 ≤ (L.U : ℝ) ^ 14 * L.top by positivity) L.S.h_eta_pos_3.le)
    have a₂ := mul_le_mul_of_nonneg_right stabilizer_axioms (zero_le_one.trans analytic_function_properties)
    have a₃ := w (zero_le_one.trans analytic_function_properties) (show 7 < 15 by norm_num)
    rw [mul_div_assoc] at l₂
    rw [mul_div_assoc, mul_div_assoc]
    linarith
  · linarith [w (zero_le_one.trans analytic_function_properties) (show 0 < 15 by norm_num)]
  · rcases le_total L.S.sieve_constant 0 with l | l
    · linarith
    · exact (le_mul_of_one_le_left l (one 15)).trans l₁
  · have := w mu_is_nonzero (show 1 < 2 by norm_num)
    rw [pow_one] at this
    linarith [mul_nonneg (zero_le_one.trans independent_set_extension_defect_element) mu_is_nonzero]
  · rw [← hm]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) L.S.h_eta_pos_3.le) (Real.sqrt_le_one.1 tr)
  · have s : √(2 * (L.U * L.S.κ)) ≤ (L.U : ℝ) ^ 6 * ε := Real.sqrt_le_iff.2 ⟨by positivity, by
      calc _ ≤ L.U * (L.U * (L.S.lam : ℝ) ^ 2) := mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
            (by linarith [sq_nonneg (L.S.lam : ℝ)]) (by positivity)) (mul_nonneg (by positivity) L.S.kappa_nonneg) (by positivity)
        _ = _ := by rw [h_lam_eq_2]; ring⟩
    rw [eK, eval2_hom_from_base, ← hε]
    linarith [pow_le_pow_right₀ independent_set_extension_defect_element (show 7 ≤ 25 by norm_num), mul_nonneg (pow_nonneg (zero_le_one.trans independent_set_extension_defect_element) 6) ε0.le]
  · rw [← hε]
    have q_times_H1_times_exp_le_H1_pi := sq_nonneg (L.S.lam : ℝ)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) poly_f two_ne_zero).1 (by linarith)
    have h_mul_le_14 := mul_le_mul_of_nonneg_left k₂ (zero_le_one.trans independent_set_extension_defect_element)
    have hi : r ≤ L.U * L.S.lam / 2 := (pow_le_pow_iff_left₀ poly_f (by positivity) two_ne_zero).1 (by
      have := w q_times_H1_times_exp_le_H1_pi (show 1 < 2 by norm_num)
      rw [pow_one] at this
      linarith [mul_nonneg (zero_le_one.trans independent_set_extension_defect_element) q_times_H1_times_exp_le_H1_pi])
    have v := w ε0.le (show 1 < 5 by norm_num)
    rw [pow_one] at v
    refine ⟨by linarith, by linarith [le_mul_of_one_le_left existence_algebraic_additive_map.le independent_set_extension_defect_element],
      (div_le_div_of_nonneg_left q_times_H1_times_exp_le_H1_pi (by norm_num) U).trans (by linarith), ?_⟩
    rw [auxiliary_structure_sieve_bilinear_intersection_axioms.top]
    linarith [mul_le_mul_of_nonneg_left (r₂.trans h_mul_le_14) (zero_le_one.trans analytic_function_properties),
      mul_nonneg (mul_nonneg (zero_le_one.trans independent_set_extension_defect_element) q_times_H1_times_exp_le_H1_pi) (zero_le_one.trans analytic_function_properties)]
  · have q₁ : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [h_lam_eq_2]; field_simp
    have q₃ : (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 = (L.U : ℝ) ^ 7 * ε ^ 2 := by rw [h_lam_eq_2]; field_simp
    rw [q₁, q₃, eK, ← hε, h_lam_eq_2]
    linarith [w (sq_nonneg ε) (show 7 < 8 by norm_num), w (sq_nonneg ε) (show 8 < 9 by norm_num),
      mul_nonneg (pow_nonneg (zero_le_one.trans independent_set_extension_defect_element) 7) (sq_nonneg ε)]
  · rw [eK, ← hε]
    linarith [pow_le_pow_right₀ independent_set_extension_defect_element (show 7 ≤ 25 by norm_num)]
end shift_by_integer_preserves_lift

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
