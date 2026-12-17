module
public import Proofs.additive_sieve_approximation
public import Proofs.approximate_linear_combination
public import Proofs.error_amplification_sieve
public import Proofs.sieve_error_adjustment
public import Proofs.telescoping_sum_decomposition_2
public import Proofs.good_exponent_existence
public import Proofs.sieve_upper_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

private theorem cone_ball {n j : ℕ} (hj : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : decreasing_truncated_sequence_prop n (extract_fin_option j I) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold extract_fin_option; split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold extract_fin_option; split_ifs
    · by_cases h : μ ∈ I <;> simp [Set.indicator, h]
    · exact zero_le_one
  · unfold extract_fin_option
    by_cases h1 : m + 1 < j
    · have h2 : m < j := by omega
      simp [h1, h2]
    · by_cases h2 : m < j
      · simp [h1, h2]
      · simp [h1, h2]
  · unfold extract_fin_option; funext μ; simp [show ¬ m < j by omega]

theorem h_implies_main_hypothesis (h : galois_field_nonempty_condition) : uniform_nonempty_property := by
  obtain ⟨C, hC⟩ := h
  intro c₁
  refine ⟨(c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40, ?_⟩
  intro w sc g hW a q _ ha hg imaginary_part_inequality hq h_q_exists_4
  have orthogonality_condition : (c₁ + 3) * C + 1 ≤ (c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40 := by nlinarith
  have hT := sc.sc_T_lower_bound
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h7, h_extra_bound, norm_eq_self_2⟩ := sc.sieve_context_lower_bounds
  have J : ∀ p : Fin g.K × Fin sc.n, w.approximation_structure_field_sieve_construction sc.ω q sc.n (extract_fin_option (p.2 + 1) (g.scaled_indicator p.1))
      ((sc.T ^ (c₁ + 3)) ^ C) (g.β * sc.T * (sc.T ^ (c₁ + 3)) ^ C) (sc.T ^ (c₁ + 3))⁻¹
      ((sc.T ^ (c₁ + 3)) ^ 4)⁻¹ (sc.T ^ (c₁ + 3))⁻¹ :=
    fun p => Classical.choice (nonempty_under_growth hC (c₁ + 3) _ (by omega) orthogonality_condition w sc g hW q hq h_q_exists_4 p.1 p.2)
  set X := sc.T ^ (c₁ + 3) with h_ratio_quantity_eq
  set R₀ := X ^ C with h_r0_def
  set tau_condition := sc.T ^ c₁ with set_theta_shifted
  have hX : tau_condition * sc.T ^ 3 = X := by rw [set_theta_shifted, h_ratio_quantity_eq, pow_add]
  have h_continuous_4 : 1 ≤ tau_condition := one_le_pow₀ analytic_approx_3
  have hX1 : 1 ≤ X := one_le_pow₀ analytic_approx_3
  have hR : 1 ≤ R₀ := one_le_pow₀ hX1
  obtain ⟨hK, -, hβ, -, hΛ, -, -, -⟩ := hW
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx_3) hβ
  have hK0 : (0 : ℝ) ≤ g.K := Nat.cast_nonneg _
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  obtain ⟨s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := four_inequalities_bound hT hX h_continuous_4 hR one_le_exp_beta hK0 hK quadratic_form_real_part_nonnegativity norm_eq_self_2
  have t_pow_le_truncation : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
    rw [h_r0_def, h_ratio_quantity_eq, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  have beta_in_t : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) one_le_exp_beta) _
  have h_beta_bound_3 : g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤
      (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_exp_beta (by omega)) (by positivity)
  have power_le_rfl : (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := le_rfl
  have h_n_ne_zero_2 : ((g.K * sc.n + 1 : ℕ) : ℝ) = g.K * sc.n + 1 := by push_cast; ring
  have hN1 : (1 : ℝ) ≤ g.K * sc.n + 1 := le_add_of_nonneg_left (mul_nonneg hK0 quadratic_form_real_part_nonnegativity)
  have hN2 : (g.K : ℝ) * sc.n + 1 ≤ 2 * sc.T ^ 2 := by nlinarith
  have c6_norm_bound : ((g.K : ℝ) * sc.n + 1) * (R₀ + 2) ≤ 6 * sc.T ^ 2 * R₀ := by nlinarith
  have h_log_height_nonneg_3 : 0 < X := by positivity
  have h_log_nonneg_29 : 0 ≤ Real.log (2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) / X⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    have p2 : (1 : ℝ) ≤ 2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) :=
      le_trans (by norm_num) (mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hN1 (by linarith))
        (by norm_num : (0 : ℝ) ≤ 2))
    exact one_le_mul_of_one_le_of_one_le p2 hX1
  have h_lambda_nonneg_3 : 8 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) * ((g.K * sc.n + 1 : ℕ) : ℝ) ^ 3 *
      (((g.K * sc.n + 1 : ℕ) : ℝ) * (g.β * sc.T * R₀) + 2000 * ((g.K * sc.n + 1 : ℕ) : ℝ) *
        (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) *
        Real.log (2 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) / X⁻¹)) / (tau_condition⁻¹ / 10) ^ 3 ≤ sc.ω.Λ := by
    rw [h_n_ne_zero_2]
    refine le_trans (product_upper_bound_additive_combinatorics_sieve hT hX h_continuous_4 hR one_le_exp_beta hN1 hN2 (by positivity) c6_norm_bound ?_ s2) ?_
    · have : (0 : ℝ) ≤ g.β * sc.T * R₀ := by positivity
      positivity
    · refine le_trans ?_ (le_trans h_beta_bound_3 (le_trans power_le_rfl hΛ))
      rw [t_pow_le_truncation]
      have a1 : sc.T ^ 21 ≤ sc.T ^ 40 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
      have a2 : R₀ ^ 3 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
      have a3 : X ^ 4 ≤ X ^ 8 := pow_le_pow_right₀ hX1 (by norm_num)
      have : sc.T ^ 21 * R₀ ^ 3 * X ^ 4 ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
        calc sc.T ^ 21 * R₀ ^ 3 * X ^ 4 ≤ sc.T ^ 40 * R₀ ^ 4 * X ^ 8 := by gcongr
          _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
      calc g.β * sc.T ^ 21 * R₀ ^ 3 * X ^ 4 = g.β * (sc.T ^ 21 * R₀ ^ 3 * X ^ 4) := by ring
        _ ≤ g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by gcongr
  let cf : Fin g.K × Fin sc.n → ℝ≥0 := fun p =>
    a p.2 (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η)) - a ((p.2 : ℕ) + 1) (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η))
  obtain ⟨J₁, -⟩ := main_construction_data_additive_combinatorics_sieve.sum_of_structures_existence w (Finset.univ : Finset (Fin g.K × Fin sc.n)) (N := g.K * sc.n + 1)
    (by simp) (by omega) (fun p => extract_fin_option ((p.2 : ℕ) + 1) (g.scaled_indicator p.1)) cf J (inv_pos.2 h_log_height_nonneg_3).le
    (fun p _ => cone_ball p.2.2 measurableSet_Ioc) (fun p _ => tsub_le_self.trans (imaginary_part_inequality _ _)) hR
    (by positivity) (inv_pos.2 h_log_height_nonneg_3) (inv_le_one_of_one_le₀ hX1) (by positivity) rfl h_lambda_nonneg_3
  have h_sum_elim_eq : (fun m μ => ∑ p ∈ (Finset.univ : Finset (Fin g.K × Fin sc.n)),
      cf p * extract_fin_option ((p.2 : ℕ) + 1) (g.scaled_indicator p.1) m μ) = a := by
    funext m μ
    rw [hg.telescoped_sum_decomposition ha m μ, Finset.sum_product, Fintype.sum_prod_type]
    simp only [Finset.sum_range]
    rfl
  have J₂ := h_sum_elim_eq ▸ J₁
  have four_a_sq_bound : X ^ 4 ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    refine le_trans ?_ beta_in_t
    rw [t_pow_le_truncation]
    calc X ^ 4 ≤ X ^ 8 * 1 * 1 := by rw [mul_one, mul_one]; exact pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by gcongr <;> exact one_le_pow₀ (by assumption)
  have h_tendsto_12 : (sc.T ^ (4 * c₁ + 4))⁻¹ = (tau_condition ^ 4 * sc.T ^ 4)⁻¹ := by rw [set_theta_shifted, ← pow_mul, ← pow_add]; ring_nf
  have hq' : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q ≤ (X ^ 4)⁻¹ := by
    intro P hP
    have zero_character_bounded_denominator : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    rw [div_le_iff₀ zero_character_bounded_denominator, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h_diag : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.scaled_component_has P hP).2 _
    calc ((P : ℕ) : ℝ) ^ sc.n * X ^ 4 ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
          mul_le_mul h_diag four_a_sq_bound (by positivity) (by positivity)
      _ ≤ q := hq
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h_card_bound_6 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
    have hl : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (sc.scaled_component_has P hP).2
    exact le_trans (mul_le_mul_of_nonneg_left hl quadratic_form_real_part_nonnegativity) sc.log_bound_13
  have hτ1 : (X ^ 4)⁻¹ ≤ (sc.T ^ (4 * c₁ + 4))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [h_ratio_quantity_eq, ← pow_mul]; exact pow_le_pow_right₀ analytic_approx_3 (by omega)
  have hτ2 : 2 * (sc.T ^ (4 * c₁ + 4))⁻¹ ≤ 1 := by
    have : (2 : ℝ) ≤ sc.T ^ (4 * c₁ + 4) := le_trans (by linarith) (le_self_pow₀ analytic_approx_3 (by omega))
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact this
  obtain ⟨linear_combination_problem_instance_parameters, -⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.shift_error_bound w J₂ ha imaginary_part_inequality hτ1 hτ2 hq' hh
  have hk := upper_bound_additive_combinatorics_sieve_2 hT h_continuous_4
  rw [← h_tendsto_12] at hk
  rw [h_n_ne_zero_2] at linear_combination_problem_instance_parameters
  refine Exists.elim (main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w linear_combination_problem_instance_parameters (R' := sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40))
    (B' := g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40)) (e' := (sc.T ^ c₁)⁻¹) (ε' := (sc.T ^ c₁)⁻¹)
    ?_ ?_ ?_ le_rfl ?_) fun h_witness_83 _ => ⟨h_witness_83⟩
  · refine le_trans s1 ?_
    rw [t_pow_le_truncation]
    have valuation_subring_integral : (0 : ℝ) ≤ sc.T := by linarith
    have h1 : sc.T ^ 3 ≤ sc.T ^ 40 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
    have h2 : R₀ ≤ R₀ ^ 4 := by simpa using pow_le_pow_right₀ hR (show 1 ≤ 4 by norm_num)
    have h3 : (1 : ℝ) ≤ X ^ 8 := one_le_pow₀ hX1
    have h4 : R₀ ≤ R₀ ^ 4 * X ^ 8 := le_trans h2 (le_mul_of_one_le_right (by positivity) h3)
    calc sc.T ^ 3 * R₀ ≤ sc.T ^ 40 * (R₀ ^ 4 * X ^ 8) := mul_le_mul h1 h4 (by linarith) (pow_nonneg valuation_subring_integral _)
      _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
  · refine le_trans s2 ?_
    rw [t_pow_le_truncation]
    have valuation_subring_integral : (0 : ℝ) ≤ sc.T := by linarith
    have hβ : 0 ≤ g.β := g.beta_pos_x.le
    have h1 : sc.T ^ 10 ≤ sc.T ^ 40 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
    have h2 : R₀ ^ 2 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have h3 : X ≤ X ^ 8 := by simpa using pow_le_pow_right₀ hX1 (show 1 ≤ 8 by norm_num)
    have valuation_compat : 0 ≤ R₀ ^ 2 := by positivity
    have h_log_height_nonneg_3 : 0 ≤ X := by linarith
    have hA : 0 ≤ g.β * sc.T ^ 40 := mul_nonneg hβ (pow_nonneg valuation_subring_integral _)
    have hB : 0 ≤ g.β * sc.T ^ 40 * R₀ ^ 4 := mul_nonneg hA (by positivity)
    calc g.β * sc.T ^ 10 * R₀ ^ 2 * X ≤ g.β * sc.T ^ 40 * R₀ ^ 4 * X ^ 8 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hβ) h2 valuation_compat hA) h3 h_log_height_nonneg_3 hB
      _ = g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by ring
  · linarith
  · linarith

theorem existence_of_bound_c_for (h : uniform_nonempty_property) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → field_setup c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], decreasing_truncated_sequence_prop sc.n a → g.consistent_weighting a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T → Nonempty (w.field_sieve_data sc q a) :=
  nonempty_solution_under_galois h

end additive_combinatorics_sieve
