module
public import Proofs.perturbation_separation_bound
public import Proofs.entropy_sieve_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.valid_modular_assignment

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {κ m N : ℕ} {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)}

theorem algebraic_inequality_for_error {c : ℕ} (hc : 10 ≤ c) {sc : sieve_parameter_context} {g : Parameters} (hE : filter_condition_structure c sc g) {κ m : ℕ} (hκ : 1 ≤ κ)
    (h_card_le_m : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 2000 : ℝ)) :
    (m : ℝ) / (g.β * sc.T) ^ c ≤ 1 / 4 ∧ 1 ≤ (g.β * sc.T) ^ c ∧
    (m : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * entropy_growth_bound (2 * ((m : ℝ) / (g.β * sc.T) ^ c)
      + 2 * sc.τ) sc.T))) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
  set T := sc.T with ht_def
  have h_sc_lower_bound : (100 : ℝ) ≤ T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  obtain ⟨⟨he, -⟩, -, -, h_bound_122, -⟩ := hE.beta_T_bounds
  have h_continuous_3 : (1 : ℝ) ≤ T ^ c := one_le_pow₀ analytic_approx
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := h_continuous_3.trans h_bound_122
  have beta_in_t : T ≤ g.β * T := by nlinarith
  set ρ : ℝ := (g.β * T) ^ c with h_rho_def_2
  have t_plus_s1_ne : T ^ 10 ≤ ρ := by
    calc T ^ 10 ≤ T ^ c := pow_le_pow_right₀ analytic_approx hc
      _ ≤ ρ := pow_le_pow_left₀ valuation_subring_integral.le beta_in_t c
  have rho_cont_diff : 1 ≤ ρ := le_trans (one_le_pow₀ analytic_approx) t_plus_s1_ne
  have h_delta_bound_3 : 0 < ρ := by linarith
  have hrp : T ^ (1 / 2000 : ℝ) ≤ T := by
    calc T ^ (1 / 2000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = T := Real.rpow_one T
  have hm1 : (m : ℝ) + 1 ≤ T ^ (1 / 2000 : ℝ) := by
    have : (m : ℝ) + 1 ≤ (κ : ℝ) * (m + 1) := by
      have : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
      nlinarith
    linarith
  have h_applied_8 : (m : ℝ) ≤ T := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_t_sq_ge_9 : (m : ℝ) / ρ ≤ (T ^ 9)⁻¹ := by
    rw [div_le_iff₀ h_delta_bound_3]
    calc (m : ℝ) ≤ T := h_applied_8
      _ = (T ^ 9)⁻¹ * T ^ 10 := by
        rw [show T ^ 10 = T ^ 9 * T by ring, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 9 valuation_subring_integral.ne'), one_mul]
      _ ≤ (T ^ 9)⁻¹ * ρ := by gcongr
  have inverse_power_bound_2 : (T ^ 9)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ T ^ 9 := le_trans (by linarith) (le_self_pow₀ analytic_approx (by norm_num))
    simpa using this
  refine ⟨h_t_sq_ge_9.trans inverse_power_bound_2, rho_cont_diff, ?_⟩
  set t : ℝ := 2 * ((m : ℝ) / ρ) + 2 * sc.τ with t_def
  have g_nonzero_tau : 0 < sc.τ := sc.tau_positive_2
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  have h_ramification_tower : sc.e ≤ 1 / T := sc.linear_log_cubic_bound
  have h_tau_le_pow : sc.τ ≤ (T ^ 8)⁻¹ := by
    have h1 : sc.τ ≤ (sc.e / T) ^ 4 := sc.tau_le_bound_2
    have h2 : sc.e / T ≤ (T ^ 2)⁻¹ := by
      rw [div_le_iff₀ valuation_subring_integral]
      calc sc.e ≤ 1 / T := h_ramification_tower
        _ = (T ^ 2)⁻¹ * T := by field_simp
    calc sc.τ ≤ (sc.e / T) ^ 4 := h1
      _ ≤ ((T ^ 2)⁻¹) ^ 4 := by gcongr
      _ = (T ^ 8)⁻¹ := by rw [inv_pow, ← pow_mul]
  have h_inv_le_3 : (T ^ 9)⁻¹ ≤ (T ^ 8)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ analytic_approx (by norm_num)
  have height_of_finite_family_nonneg : 0 ≤ t := by positivity
  have ht : t ≤ 4 * (T ^ 8)⁻¹ := by
    have : (m : ℝ) / ρ ≤ (T ^ 8)⁻¹ := h_t_sq_ge_9.trans h_inv_le_3
    linarith
  have h_inv_t8_bound : 4 * (T ^ 8)⁻¹ ≤ 1 / 2 := by
    have : (8 : ℝ) ≤ T ^ 8 := le_trans (by linarith) (le_self_pow₀ analytic_approx (by norm_num))
    have z_sub_x_ne_zero : (T ^ 8)⁻¹ ≤ 1 / 8 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; simpa using this
    linarith
  have hsq : √t ≤ 2 * (T ^ 4)⁻¹ := by
    rw [Real.sqrt_le_left (by positivity)]
    calc t ≤ 4 * (T ^ 8)⁻¹ := ht
      _ = (2 * (T ^ 4)⁻¹) ^ 2 := by rw [mul_pow, inv_pow, ← pow_mul]; norm_num
  have h_binomial_expansion : Real.binEntropy t ≤ 6 * (T ^ 4)⁻¹ := by
    have := binary_entropy_sqrt_bound height_of_finite_family_nonneg (ht.trans h_inv_t8_bound)
    linarith
  have htT : t * T ≤ 4 * (T ^ 4)⁻¹ := by
    calc t * T ≤ 4 * (T ^ 8)⁻¹ * T := by gcongr
      _ = 4 * (T ^ 4)⁻¹ * (T ^ 3)⁻¹ := by
        rw [show T ^ 8 = T ^ 4 * T ^ 3 * T by ring]
        field_simp
      _ ≤ 4 * (T ^ 4)⁻¹ * 1 := by
        gcongr
        exact inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
      _ = 4 * (T ^ 4)⁻¹ := by ring
  have third_component_4 : entropy_growth_bound t T ≤ 4 * (T ^ 2)⁻¹ := by
    unfold entropy_growth_bound
    rw [Real.sqrt_le_left (by positivity)]
    calc Real.binEntropy t + t * T ≤ 10 * (T ^ 4)⁻¹ := by linarith
      _ ≤ (4 * (T ^ 2)⁻¹) ^ 2 := by
        rw [mul_pow, inv_pow, ← pow_mul]
        have : (0 : ℝ) ≤ (T ^ 4)⁻¹ := inv_nonneg.2 (pow_nonneg valuation_subring_integral.le 4)
        norm_num
        linarith
  have h_e_le_e_pow_10 : sc.e ≤ (T ^ 2)⁻¹ := by
    calc sc.e ≤ (T ^ c)⁻¹ := he
      _ ≤ (T ^ 2)⁻¹ := by
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_right₀ analytic_approx (by omega)
  have log_height_bound : 50 * sc.e + (20 * sc.e + 20 * entropy_growth_bound t T) ≤ 150 * (T ^ 2)⁻¹ := by linarith
  have h_factorization_6 : (m : ℝ) * ((κ * (m + 1) : ℕ) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
    push_cast
    have h2 : T ^ (1 / 1000 : ℝ) = T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) := by
      rw [← Real.rpow_add valuation_subring_integral]; norm_num
    rw [h2]
    have remainder_bound : (m : ℝ) ≤ T ^ (1 / 2000 : ℝ) := by linarith
    exact mul_le_mul remainder_bound h_card_le_m (by positivity) (by positivity)
  have hfin : T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [← ht_def]
    have hA : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have hB : T ^ ((1 / 3 : ℝ) ^ 5) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have half_r_s_eq : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
      rw [← Real.rpow_add valuation_subring_integral]; norm_num
    have hneg : T ^ (-((1 / 3 : ℝ) ^ 5)) = (T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ := Real.rpow_neg valuation_subring_integral.le _
    rw [hneg]
    have hpos : 0 < T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_pos_of_pos valuation_subring_integral _
    have hX : 0 < T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) :=
      mul_pos (Real.rpow_pos_of_pos valuation_subring_integral _) (mul_pos (by norm_num) (inv_pos.2 (pow_pos valuation_subring_integral 2)))
    have h_power_eq : (150 : ℝ) ≤ T :=
      le_trans (by norm_num : (150 : ℝ) ≤ 10 ^ 3)
        ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 3 ≤ 5000)).trans hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1)
    rw [show (T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ = 1 / T ^ ((1 / 3 : ℝ) ^ 5) from (one_div _).symm, le_div_iff₀ hpos]
    have hc0 : (0 : ℝ) ≤ 150 * (T ^ 2)⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.2 (sq_nonneg T))
    calc T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) * T ^ ((1 / 3 : ℝ) ^ 5)
        ≤ T ^ (1 / 2 : ℝ) * (150 * (T ^ 2)⁻¹) * T ^ (1 / 2 : ℝ) := by gcongr
      _ = 150 * (T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ)) * (T ^ 2)⁻¹ := by ring
      _ = 150 / T := by rw [half_r_s_eq]; field_simp
      _ ≤ 1 := by rw [div_le_one valuation_subring_integral]; exact h_power_eq
  calc (m : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * entropy_growth_bound t T)))
      = ((m : ℝ) * ((κ * (m + 1) : ℕ) : ℝ)) * (50 * sc.e + (20 * sc.e + 20 * entropy_growth_bound t T)) := by ring
    _ ≤ T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) := by
      have rational_in_zmultiples_implies_zero : 0 ≤ entropy_growth_bound t T := Real.sqrt_nonneg _
      apply mul_le_mul h_factorization_6 log_height_bound (by linarith) (Real.rpow_nonneg valuation_subring_integral.le _)
    _ ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := hfin

section sigma_type_of_fin_pairs

variable {σ : Type} [Fintype σ]

omit [Fintype σ] in
private theorem polynomial_coefficient_bound_sieve_main_bound {m : ℕ} (a : ℤ) (ha : |a| ≤ 2) (Z : Fin (m + 1) → ℤ) (R : ℤ)
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ j, |Z j| ≤ R) (l : Fin (m + 1)) : |binomial_power_matrix a Z l| ≤ (m + 1) * 4 ^ m * R := by
  have r_nonneg : 0 ≤ R := (abs_nonneg _).trans (one_point_weighted_sum_probabilistic_independence_bounds 0)
  have log_height_bound : ∀ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| ≤ 4 ^ m * R := by
    intro j
    have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.2
    have hc : (((j : ℕ).choose l : ℕ) : ℤ) ≤ 2 ^ m := by
      have := (Nat.choose_le_two_pow (j : ℕ) l).trans (Nat.pow_le_pow_right (by norm_num) hj)
      exact_mod_cast this
    have hp : |a| ^ ((j : ℕ) - l) ≤ 2 ^ m := by
      calc |a| ^ ((j : ℕ) - l) ≤ 2 ^ ((j : ℕ) - l) := pow_le_pow_left₀ (abs_nonneg a) ha _
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    calc (((j : ℕ).choose l : ℕ) : ℤ) * |a| ^ ((j : ℕ) - l) * |Z j| ≤ 2 ^ m * 2 ^ m * R := by
          apply mul_le_mul (mul_le_mul hc hp (by positivity) (by positivity)) (one_point_weighted_sum_probabilistic_independence_bounds j) (abs_nonneg _)
            (by positivity)
      _ = 4 ^ m * R := by rw [← mul_pow]; norm_num
  have hsum : binomial_power_matrix a Z l = ∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j := by
    simp [binomial_power_matrix, binomial_lower_triangular_matrix, Matrix.mulVec, dotProduct]
  rw [hsum]
  calc |∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j|
      ≤ ∑ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (m + 1), 4 ^ m * R := Finset.sum_le_sum fun j _ => log_height_bound j
    _ = (m + 1) * 4 ^ m * R := by simp [Finset.sum_const, Finset.card_univ]; ring

theorem cardinality_exp_bound {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) [NeZero N] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) {pairwise_ord_bounded : ℝ}
    (hR1 : 1 ≤ pairwise_ord_bounded) (h_lifted_eval_bound : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded)
    (h_card_le_m : (κ : ℝ) * (m + 1) * (1 + Real.log pairwise_ord_bounded) ≤ sc.T ^ (1 / 2000 : ℝ))
    (v : option_int_type) (boolean_component_weight : v = some (-1) ∨ v = some (-2) ∨ v = none) (i' : ℕ) :
    ((Finset.univ.image fun x : lifted_state 𝓔 N => filter_truncation v i' (lifted_eval 𝓔 N x)).card : ℝ) ≤ Real.exp sc.T := by
  classical
  set R : ℕ := ⌈pairwise_ord_bounded⌉₊ with r_def
  set B : ℕ := (m + 1) * 4 ^ m * R with b_def
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ x α, |lifted_eval 𝓔 N x α| ≤ (R : ℤ) := by
    intro x α
    have h1 := h_lifted_eval_bound x α
    have h2 : pairwise_ord_bounded ≤ (R : ℝ) := Nat.le_ceil _
    have : ((|lifted_eval 𝓔 N x α| : ℤ) : ℝ) ≤ ((R : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h_p_divides : ∀ x p, |filter_truncation v i' (lifted_eval 𝓔 N x) p| ≤ (B : ℤ) := by
    intro x p
    have r_nonneg : (0 : ℤ) ≤ R := by positivity
    have hB1 : (R : ℤ) ≤ B := by
      have : (1 : ℤ) ≤ (m + 1) * 4 ^ m := by
        have : (1 : ℤ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
        nlinarith
      push_cast [b_def]
      nlinarith
    rcases boolean_component_weight with rfl | rfl | rfl
    · simp only [filter_truncation, filter_transform]
      have := polynomial_coefficient_bound_sieve_main_bound (m := m) (-1) (by norm_num) (fun l => lifted_eval 𝓔 N x (p.1, l)) R
        (fun j => one_point_weighted_sum_probabilistic_independence_bounds x _) p.2
      push_cast [b_def]; exact this
    · simp only [filter_truncation, filter_transform]
      have := polynomial_coefficient_bound_sieve_main_bound (m := m) (-2) (by norm_num) (fun l => lifted_eval 𝓔 N x (p.1, l)) R
        (fun j => one_point_weighted_sum_probabilistic_independence_bounds x _) p.2
      push_cast [b_def]; exact this
    · simp only [filter_truncation, filter_transform, Function.comp]
      exact (one_point_weighted_sum_probabilistic_independence_bounds x _).trans hB1
  set hensel_lift_main := Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i'}
  have hsub : (Finset.univ.image fun x : lifted_state 𝓔 N => filter_truncation v i' (lifted_eval 𝓔 N x)) ⊆
      Fintype.piFinset fun _ : hensel_lift_main => Finset.Icc (-(B : ℤ)) B := by
    intro f hf
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hf
    rw [Fintype.mem_piFinset]
    intro p
    exact Finset.mem_Icc.2 (abs_le.1 (h_p_divides x p))
  have card_dependent_le_n : Fintype.card hensel_lift_main ≤ κ * (m + 1) := by
    simp only [hensel_lift_main, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans (by simp))
  have hcard : (Finset.univ.image fun x : lifted_state 𝓔 N => filter_truncation v i' (lifted_eval 𝓔 N x)).card ≤
      (2 * B + 1) ^ Fintype.card hensel_lift_main := by
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
    congr 1
    omega
  set T := sc.T with ht_def
  have h_sc_lower_bound : (100 : ℝ) ≤ T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have h_log_nonneg_59 : 0 ≤ Real.log pairwise_ord_bounded := Real.log_nonneg hR1
  have hy0 : (0 : ℝ) < 2 * B + 1 := by positivity
  have h_eventually_bound_2 : (R : ℝ) ≤ 2 * pairwise_ord_bounded := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ pairwise_ord_bounded)
    linarith
  have composed_bound_ge_one : (1 : ℝ) ≤ R := by
    have : (1 : ℕ) ≤ R := Nat.one_le_iff_ne_zero.2 (by
      intro h0; have := Nat.le_ceil pairwise_ord_bounded; rw [← r_def, h0] at this; push_cast at this; linarith)
    exact_mod_cast this
  have log_height_eq : Real.log (2 * B + 1) ≤ 5 * (m + 1) * (1 + Real.log pairwise_ord_bounded) := by
    have hy : (2 * (B : ℝ) + 1) ≤ 6 * ((m + 1) * (4 ^ m * pairwise_ord_bounded)) := by
      have hB : (B : ℝ) = (m + 1) * 4 ^ m * R := by push_cast [b_def]; ring
      have h4 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      have hm1 : (1 : ℝ) ≤ m + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
      rw [hB]
      have H_product_rule : (1 : ℝ) ≤ (m + 1) * 4 ^ m := by nlinarith
      nlinarith
    have hpos : (0 : ℝ) < (m + 1) * (4 ^ m * pairwise_ord_bounded) := by positivity
    have reduction_coordinate_height_dichotomy : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    have hm : Real.log (m + 1) ≤ m := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m + 1); linarith
    have h4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc Real.log (2 * B + 1) ≤ Real.log (6 * ((m + 1) * (4 ^ m * pairwise_ord_bounded))) :=
          Real.log_le_log hy0 hy
      _ = Real.log 6 + (Real.log (m + 1) + (m * Real.log 4 + Real.log pairwise_ord_bounded)) := by
          rw [Real.log_mul (by norm_num) hpos.ne', Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ 5 + (m + (3 * m + Real.log pairwise_ord_bounded)) := by nlinarith
      _ ≤ 5 * (m + 1) * (1 + Real.log pairwise_ord_bounded) := by nlinarith
  have hn : (Fintype.card hensel_lift_main : ℝ) ≤ κ * (m + 1) := by exact_mod_cast card_dependent_le_n
  have exp_nilpotent_intertiner : ((2 * B + 1 : ℕ) : ℝ) ^ Fintype.card hensel_lift_main = Real.exp (Fintype.card hensel_lift_main * Real.log (2 * B + 1)) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]; push_cast; ring
  calc ((Finset.univ.image fun x : lifted_state 𝓔 N => filter_truncation v i' (lifted_eval 𝓔 N x)).card : ℝ)
      ≤ ((2 * B + 1 : ℕ) : ℝ) ^ Fintype.card hensel_lift_main := by exact_mod_cast hcard
    _ = Real.exp (Fintype.card hensel_lift_main * Real.log (2 * B + 1)) := exp_nilpotent_intertiner
    _ ≤ Real.exp T := by
      apply Real.exp_le_exp.2
      have h_log_nonneg_36 : 0 ≤ Real.log (2 * B + 1) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ B from Nat.cast_nonneg B])
      rcases Nat.eq_zero_or_pos κ with h_nonneg_expression | h_nonneg_expression
      · have : Fintype.card hensel_lift_main = 0 := Nat.eq_zero_of_le_zero (by simpa [h_nonneg_expression] using card_dependent_le_n)
        rw [this]; simp; linarith
      · have h_kappa_ge_one : (1 : ℝ) ≤ κ := by exact_mod_cast h_nonneg_expression
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have h_log_height_nonneg_4 : (0 : ℝ) ≤ κ * (m + 1) * (1 + Real.log pairwise_ord_bounded) := by positivity
        have hm1 : (m : ℝ) + 1 ≤ T ^ (1   / 2000 : ℝ) := by
          have h1 : (m : ℝ) + 1 ≤ κ *     (m + 1) * (1 + Real.log pairwise_ord_bounded) := by
            have h2 : (m : ℝ) + 1 ≤ κ     * (m + 1) := by nlinarith
            have h3 : (κ : ℝ) * (m + 1)   ≤ κ * (m + 1) * (1 + Real.log pairwise_ord_bounded) := by
              have : (0 : ℝ) ≤ κ * (m     + 1) := by positivity
              nlinarith
            linarith
          linarith
        have half_r_s_eq : T ^ (1 / 2 : ℝ) *  T ^ (1 / 2 : ℝ) = T := by
          rw [← Real.rpow_add valuation_subring_integral]; norm_num
        have y_lt_bound : T ^ (1 / 4 : ℝ)    * T ^ (1 / 4 : ℝ) = T ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add valuation_subring_integral]; norm_num
        have hA : T ^ (1 / 2000 : ℝ) ≤    T ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h5 : (5 : ℝ) ≤ T ^ (1 / 2    : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) valuation_subring_integral.le]; linarith
        have hp0 : 0 ≤ T ^ (1 / 2000 :    ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
        have zero_character_bounded_denominator : 0 ≤ T ^ (1 / 4 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
        have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
        have H_product_rule : ((m : ℝ) + 1) * (κ * (m + 1) * (1 + Real.log pairwise_ord_bounded)) ≤
            T ^ (1 / 2000 : ℝ) * T ^ (1   / 2000 : ℝ) := mul_le_mul hm1 h_card_le_m h_log_height_nonneg_4 hp0
        have f_e_times_bound : T ^ (1 / 2000 :    ℝ) * T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) :=
          mul_le_mul hA hA hp0 zero_character_bounded_denominator
        calc (Fintype.card hensel_lift_main : ℝ) * Real.log (2 * B + 1)
            ≤ (κ * (m + 1)) * (5 * (m     + 1) * (1 + Real.log pairwise_ord_bounded)) :=
              mul_le_mul hn log_height_eq h_log_nonneg_36 (by positivity)
          _ = 5 * (((m : ℝ) + 1) * (κ     * (m + 1) * (1 + Real.log pairwise_ord_bounded))) := by ring
          _ ≤ 5 * T ^ (1 / 2 : ℝ) := by   rw [← y_lt_bound]; linarith
          _ ≤ T ^ (1 / 2 : ℝ) * T ^ (1    / 2 : ℝ) := mul_le_mul_of_nonneg_right h5 height_bound_with_discriminant_height_and_lattice_definitions
          _ = T := half_r_s_eq

end sigma_type_of_fin_pairs

end spectral_character_approximation.valid_modular_assignment
