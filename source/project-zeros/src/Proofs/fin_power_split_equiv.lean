module

public import Proofs.sieve_parity_reduction
public import Proofs.sieve_parity_spectral_tools
public import Proofs.admissible_function_sieve
public import Proofs.solution_transport_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

private theorem half_lt_pow_succ {n a : ℕ} (h : a < 2 ^ (n + 1)) : a / 2 < 2 ^ n := by
  rw [pow_succ] at h
  generalize 2 ^ n = N at h ⊢
  omega

private theorem double_plus_bit_lt_pow_succ {n a b : ℕ} (h : a < 2 ^ n) (hb : b ≤ 1) : 2 * a + b < 2 ^ (n + 1) := by
  rw [pow_succ]
  generalize 2 ^ n = N at h ⊢
  omega

private theorem fin_val_half_lt_pow {n : ℕ} (l : Fin (2 ^ (n + 1))) : l.val / 2 < 2 ^ n := half_lt_pow_succ l.isLt

private theorem fin_double_lt_pow_succ {n : ℕ} (i : Fin (2 ^ n)) : 2 * i.val < 2 ^ (n + 1) := double_plus_bit_lt_pow_succ (b := 0) i.isLt (by norm_num)

private theorem fin_double_plus_one_lt_pow_succ {n : ℕ} (i : Fin (2 ^ n)) : 2 * i.val + 1 < 2 ^ (n + 1) := double_plus_bit_lt_pow_succ i.isLt le_rfl

private def prod_fin_split_equiv (σ : Type) (n : ℕ) : σ × Fin (2 ^ (n + 1)) ≃ (σ × Fin (2 ^ n)) ⊕ (σ × Fin (2 ^ n)) where
  toFun x := if x.2.val % 2 = 0 then Sum.inl (x.1, ⟨x.2.val / 2, fin_val_half_lt_pow x.2⟩)
    else Sum.inr (x.1, ⟨x.2.val / 2, fin_val_half_lt_pow x.2⟩)
  invFun := Sum.elim (fun y => (y.1, ⟨2 * y.2.val, fin_double_lt_pow_succ y.2⟩))
    (fun y => (y.1, ⟨2 * y.2.val + 1, fin_double_plus_one_lt_pow_succ y.2⟩))
  left_inv := by
    rintro ⟨a, l⟩
    by_cases hl : l.val % 2 = 0
    · simp only [hl, ite_true, Sum.elim_inl]
      exact Prod.ext rfl (Fin.ext (by simp only; omega))
    · simp only [hl, ite_false, Sum.elim_inr]
      exact Prod.ext rfl (Fin.ext (by simp only; omega))
  right_inv := by
    rintro (⟨a, i⟩ | ⟨a, i⟩)
    · have h1 : (2 * i.val) % 2 = 0 := by omega
      simp only [Sum.elim_inl, h1, ite_true]
      exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by simp only; omega)))
    · have h1 : ¬ (2 * i.val + 1) % 2 = 0 := by omega
      simp only [Sum.elim_inr, h1, ite_false]
      exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by simp only; omega)))

private def prod_fin_zero_equiv (σ : Type) : σ × Fin (2 ^ 0) ≃ σ where
  toFun := Prod.fst
  invFun x := (x, ⟨0, by norm_num⟩)
  left_inv := by
    rintro ⟨a, l⟩
    exact Prod.ext rfl (Fin.ext (by have := l.isLt; simp only [pow_zero] at this ⊢; omega))
  right_inv := fun _ => rfl

private theorem min_scaled_identity (a b : ℝ≥0) : 2 * min (min 1 (a - b)) (1 / 2) = min 1 (2 * a - 2 * b) := by
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_mul, NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_one, NNReal.coe_ofNat,
    NNReal.coe_div]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem min_shifted_identity (a b : ℝ≥0) : 2 * (min 1 (a - b) - 1 / 2) = min 1 (2 * a - (2 * b + 1)) := by
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_mul, NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_one, NNReal.coe_ofNat,
    NNReal.coe_div, NNReal.coe_add]
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem recursive_step_via_parity_split {σ : Type} (P : σ → grid_function_type) (n : ℕ) :
    (fun a => sum_elim_scaled_pair_sieve_parity_and_spectral_tools (min_scaled_offset_function n P) (prod_fin_split_equiv σ n a)) = min_scaled_offset_function (n + 1) P := by
  funext x j k
  obtain ⟨x, l⟩ := x
  have hp : (2 : ℝ≥0) ^ (n + 1) * P x j k = 2 * ((2 : ℝ≥0) ^ n * P x j k) := by ring
  by_cases hl : l.val % 2 = 0
  · have e1 : l.val = 2 * (l.val / 2) := by omega
    have linear_le_tower : ((l.val : ℕ) : ℝ≥0) = 2 * ((l.val / 2 : ℕ) : ℝ≥0) := by
      calc ((l.val : ℕ) : ℝ≥0) = ((2 * (l.val / 2) : ℕ) : ℝ≥0) := congrArg _ e1
        _ = 2 * ((l.val / 2 : ℕ) : ℝ≥0) := by push_cast; ring
    simp only [prod_fin_split_equiv, Equiv.coe_fn_mk, hl, ite_true, sum_elim_scaled_pair_sieve_parity_and_spectral_tools, Sum.elim_inl, scale_predicate, cap_threshold, min_scaled_offset_function]
    rw [hp, linear_le_tower]
    exact min_scaled_identity _ _
  · have e1 : l.val = 2 * (l.val / 2) + 1 := by omega
    have linear_le_tower : ((l.val : ℕ) : ℝ≥0) = 2 * ((l.val / 2 : ℕ) : ℝ≥0) + 1 := by
      calc ((l.val : ℕ) : ℝ≥0) = ((2 * (l.val / 2) + 1 : ℕ) : ℝ≥0) := congrArg _ e1
        _ = 2 * ((l.val / 2 : ℕ) : ℝ≥0) + 1 := by push_cast; ring
    simp only [prod_fin_split_equiv, Equiv.coe_fn_mk, hl, ite_false, sum_elim_scaled_pair_sieve_parity_and_spectral_tools, Sum.elim_inr, scale_predicate, subtract_threshold_admissible_function_sieve, min_scaled_offset_function]
    rw [hp, linear_le_tower]
    exact min_shifted_identity _ _

private theorem base_case_of_recursive_construction {σ : Type} {P : σ → grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : ∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) :
    min_scaled_offset_function 0 P = fun a => P (prod_fin_zero_equiv σ a) := by
  funext x j k
  obtain ⟨x, l⟩ := x
  have hl : (l : ℕ) = 0 := by have := l.isLt; simp only [pow_zero] at this; omega
  simp only [min_scaled_offset_function, pow_zero, one_mul, hl, Nat.cast_zero, tsub_zero, prod_fin_zero_equiv, Equiv.coe_fn_mk]
  exact min_eq_right ((hP x).2.1 j k)

private theorem power_pi_bound {X B : ℝ} {n h₀ : ℕ} (hn : n ≤ h₀) (hB : 0 ≤ B) (h : 2 ^ h₀ * X ≤ B) :
    2 ^ n * X ≤ B := by
  rcases le_total 0 X with hX | hX
  · exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hX) h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hX) hB

theorem main_descent_step_sieve_parity_and_spectral_tools : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → grid_function_type} {D R o ε S S₁ radius_val : ℝ} (e j h₀ : ℕ),
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → zc ≤ Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) → e * Real.log 2 ≤ z → 1 ≤ z →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ S₁ →
    2 ^ h₀ * (10 ^ 5 * (Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + 1)) ≤ S₁ →
    10 ^ 12 * (S₁ ^ 6 * Real.log S) ≤ S → 2 ^ h₀ * R ≤ S₁ / 16 →
    2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 →
    e * Real.log 2 + (30 * h₀ + 60) * Real.log sc.T ≤ U →
    lo + (c + 30) * Real.log sc.T ≤ U - 30 * h₀ * Real.log sc.T → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + radius_val) ≤ S₁ / 8 → sc.T ^ 10 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j ≤ 2 * sc.T ^ 10 →
    2 * j * h₀ ≤ e →
    ∀ s : approximation_data_admissible_function_sieve w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ s' : approximation_data_admissible_function_sieve w sc h η (min_scaled_offset_function h₀ P) (fun _ => 2 ^ (e - 2 * j * h₀)) (2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S))
          (2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + radius_val))
          (2 ^ h₀ * (o + 70 * radius_val)) (2 ^ h₀ * (ε + 4 * o₁ sc)),
        ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) s.y lo U δ →
          zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (min_scaled_offset_function h₀ P)) s'.y lo (U - 30 * h₀ * Real.log sc.T) (2 ^ h₀ * (δ + 4 * o₁ sc)) := by
  obtain ⟨c, hc⟩ := main_reduction_theorem_sieve_parity_and_spectral_tools
  refine ⟨c, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ h_growth_2 h_sigma_8 P D R o ε S S₁ radius_val e j h₀ hT hce hSup intro_hypothesis coeff_complex_height_bound hz_mem coordinate_satisfies_H w_matrix_bound h_matrix_eq
    hS1 hsq hS term_aqusaj hD extension_defect hlo linarith_step h_derivation_in hUT h_r_le_8d hj1 hj2 h_eq_result s
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := by linarith
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_lower_bound_6 : (10 : ℝ) ^ 9 ≤ S₁ := h_matrix_eq.h_height_lower_bound_2
  have h_s_one_ge : (1 : ℝ) ≤ S₁ := le_trans (by norm_num) h_lower_bound_6
  have h_s1_pos : (0 : ℝ) < S₁ := by linarith
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg h_s_one_ge
  have h_mult_bound_sum : (100 : ℝ) ≤ S := h_matrix_eq.s_lower_bound_2
  have h_u_pos : (0 : ℝ) < S := by linarith
  have h_log_le_7 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hδr : 0 ≤ radius_val := le_trans (by positivity) h_matrix_eq.delta_lower_bound
  have ho₁ : 0 ≤ o₁ sc := by
    unfold o₁ zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_nonneg valuation_subring_integral _
  have hK : 0 ≤ 50 * S₁ ^ 6 * Real.log S := by positivity
  have norm_nonneg_z : (0 : ℝ) ≤ z := by linarith
  have hcz : (0 : ℝ) ≤ (Fintype.card σ : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) norm_nonneg_z
  have hA : ∀ n n' : ℕ, n ≤ n' → 5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ ≤
      5000 * Real.sqrt (2 ^ n' * Fintype.card σ * z) * Real.log S₁ := by
    intro n n' hnn
    have h1 : (2 : ℝ) ^ n * Fintype.card σ * z ≤ 2 ^ n' * Fintype.card σ * z := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hnn) hcz
    have h2 := Real.sqrt_le_sqrt h1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hL
  have h_poly_coeff_nonneg : ∀ n : ℕ, 0 ≤ 5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ := fun n => by
    positivity
  have key : ∀ n : ℕ, n ≤ h₀ → ∀ k : ℕ, k = e - 2 * j * n →
      ∃ s' : approximation_data_admissible_function_sieve w sc h η (min_scaled_offset_function n P) (fun _ => 2 ^ k)
          (2 ^ n * D + (2 ^ n - 1) * (50 * S₁ ^ 6 * Real.log S))
          (2 ^ n * R + (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + radius_val))
          (2 ^ n * o + (2 ^ n - 1) * (70 * radius_val)) (2 ^ n * ε + (2 ^ n - 1) * (4 * o₁ sc)),
        ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) s.y lo U δ →
          zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (min_scaled_offset_function n P)) s'.y lo (U - 30 * n * Real.log sc.T)
            (2 ^ n * δ + (2 ^ n - 1) * (4 * o₁ sc)) := by
    intro n
    induction n with
    | zero =>
      intro _ k hk
      obtain rfl : k = e := by simpa using hk
      rw [base_case_of_recursive_construction intro_hypothesis]
      obtain ⟨s₁, hs₁⟩ := spectral_character_approximation.main_sieve_estimate.bounded_index_compression.transport_across_equiv_bounded_index_compression (prod_fin_zero_equiv σ) s
      obtain ⟨s₂, hs₂⟩ := approximation_data_admissible_function_sieve.mono (D' := 2 ^ 0 * D + (2 ^ 0 - 1) * (50 * S₁ ^ 6 * Real.log S))
        (R' := 2 ^ 0 * R + (2 ^ 0 - 1) * (5000 * Real.sqrt (2 ^ 0 * Fintype.card σ * z) * Real.log S₁ + radius_val))
        (o' := 2 ^ 0 * o + (2 ^ 0 - 1) * (70 * radius_val)) (ε' := 2 ^ 0 * ε + (2 ^ 0 - 1) * (4 * o₁ sc))
        (by simp) (by simp) (by simp) (by simp) s₁
      refine ⟨s₂, fun δ hδ => ?_⟩
      rw [hs₂]
      exact mono_in_U_delta (by simp) (by simp) (hs₁ lo U δ hδ)
    | succ n ih =>
      intro hn k hk
      have hn' : n ≤ h₀ := Nat.le_of_succ_le hn
      obtain ⟨snoc_extend, hsn⟩ := ih hn' (e - 2 * j * n) rfl
      obtain rfl : k = e - 2 * j * n - 2 * j := by rw [hk, Nat.sub_sub, mul_add, mul_one]
      have hmul : 2 * j * n + 2 * j ≤ e := by
        have := (Nat.mul_le_mul_left (2 * j) hn).trans h_eq_result
        rwa [mul_add, mul_one] at this
      have hpn : (2 : ℝ) ^ n ≤ 2 ^ h₀ := pow_le_pow_right₀ (by norm_num) hn'
      have h_remainder_13 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have h_one_le_two_pow : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
      have h_n1_le_h0 : ((n + 1 : ℕ) : ℝ) ≤ h₀ := by exact_mod_cast hn
      have hcard : ((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) = 2 ^ n * Fintype.card σ := by
        rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
      have log_height_bound_9 : 0 ≤ 30 * (n : ℝ) * Real.log sc.T := by positivity
      have zeta_root_cond : zeta_root_condition w sc h η m k₀ k₁ lo (U - 30 * n * Real.log sc.T + 30 * Real.log sc.T) zc :=
        zeta_root_condition.mono (by linarith) hSup
      have h_log_upper_2 : zc ≤ Real.log ((2 ^ (e - 2 * j * n - 2 * j) : ℕ) : ℝ) := by
        refine coeff_complex_height_bound.trans (Real.log_le_log (by positivity) ?_)
        have hle : e - 2 * j * h₀ ≤ e - 2 * j * n - 2 * j := by
          rw [Nat.sub_sub]
          exact Nat.sub_le_sub_left (by have := Nat.mul_le_mul_left (2 * j) hn; rwa [mul_add, mul_one] at this) e
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
      have h_log_bound_103 : ((e - 2 * j * n : ℕ) : ℝ) * Real.log 2 ≤ z :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le e _)
          (Real.log_nonneg (by norm_num))) hz_mem
      have h_pow_card_bound : (2 : ℝ) ^ n * ((Fintype.card σ : ℝ) * z) ≤ 2 ^ h₀ * ((Fintype.card σ : ℝ) * z) :=
        mul_le_mul_of_nonneg_right hpn hcz
      have card_bound_13 : 2 * ((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) := by
        rw [hcard]
        rw [pow_succ] at w_matrix_bound
        linarith
      have sq_nonneg_s1 : 2 * ((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z ≤ S₁ := by
        rw [hcard]
        rw [pow_succ] at hS1
        linarith
      have h_sqrt_log_bound_2 : 10 ^ 5 * Real.sqrt (((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z) * Real.log S₁ ≤ S₁ := by
        rw [hcard]
        have h1 := hA n h₀ hn'
        have h2 : 0 ≤ 10 ^ 5 * (Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + 1) := by positivity
        have h3 := mul_le_mul_of_nonneg_right h_one_le_two_pow h2
        linarith
      have h_integrally_closed : 2 ^ n * R + (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + radius_val)
          ≤ S₁ / 8 := by
        have h1 := hA n h₀ hn'
        have h2 := h_poly_coeff_nonneg n
        have h3 : 2 ^ n * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + radius_val) ≤ S₁ / 8 :=
          power_pi_bound hn' (by positivity) h_r_le_8d
        have h4 : (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + radius_val) ≤
            2 ^ n * (5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + radius_val) := by
          have := mul_le_mul_of_nonneg_left (add_le_add_right h1 radius_val) (by positivity : (0 : ℝ) ≤ 2 ^ n)
          linarith
        linarith
      have h_clearable_product : 2 ^ n * D + (2 ^ n - 1) * (50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 := by
        have h3 : 2 ^ n * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 := power_pi_bound hn' (by positivity) hD
        linarith
      have h_log_two_bound : ((e - 2 * j * n : ℕ) : ℝ) * Real.log 2 + 60 * Real.log sc.T ≤
          U - 30 * n * Real.log sc.T := by
        have h1 : ((e - 2 * j * n : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e _
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
        have h3 : (n : ℝ) ≤ h₀ := by exact_mod_cast hn'
        have h4 := mul_le_mul_of_nonneg_right h3 h_log_abs_norm
        linarith
      have h_nnreal_lo : lo + (c + 30) * Real.log sc.T ≤ U - 30 * n * Real.log sc.T - 30 * Real.log sc.T := by
        have h4 := mul_le_mul_of_nonneg_right h_n1_le_h0 h_log_abs_norm
        push_cast at h4
        linarith
      have h_u_log_bound : U - 30 * n * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
      have two_j_le_sub : 2 * j ≤ e - 2 * j * n := Nat.le_sub_of_add_le (by rw [add_comm]; exact hmul)
      have nonunit_preservation : 1 ≤ Fintype.card (σ × Fin (2 ^ n)) := by
        rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos h_derivation_in (Nat.two_pow_pos _)
      obtain ⟨s₁, -, hs₁⟩ := hc (U := U - 30 * n * Real.log sc.T) (e - 2 * j * n) j hT hce zeta_root_cond
        (product_fin n intro_hypothesis) h_log_upper_2 h_log_bound_103 coordinate_satisfies_H card_bound_13 h_matrix_eq sq_nonneg_s1 h_sqrt_log_bound_2 hS h_integrally_closed h_clearable_product h_log_two_bound h_nnreal_lo linarith_step nonunit_preservation h_u_log_bound hj1 hj2 two_j_le_sub snoc_extend
      obtain ⟨s₂, hs₂⟩ := spectral_character_approximation.main_sieve_estimate.bounded_index_compression.transport_across_equiv_bounded_index_compression (prod_fin_split_equiv σ n) s₁
      rw [← recursive_step_via_parity_split P n]
      have h_eventually_bound_2 : 2 * (2 ^ n * R + (2 ^ n - 1) * (5000 * Real.sqrt (2 ^ n * Fintype.card σ * z) * Real.log S₁ + radius_val))
          + 5000 * Real.sqrt (((Fintype.card (σ × Fin (2 ^ n)) : ℕ) : ℝ) * z) * Real.log S₁ + radius_val ≤
          2 ^ (n + 1) * R + (2 ^ (n + 1) - 1) *
            (5000 * Real.sqrt (2 ^ (n + 1) * Fintype.card σ * z) * Real.log S₁ + radius_val) := by
        rw [hcard]
        have h1 := hA n (n + 1) (Nat.le_succ n)
        have h2 : (0 : ℝ) ≤ 2 ^ (n + 1) - 1 := by rw [pow_succ]; linarith
        have h3 := mul_le_mul_of_nonneg_left (add_le_add_right h1 radius_val) h2
        rw [pow_succ] at h3 ⊢
        linarith
      obtain ⟨s₃, hs₃⟩ := approximation_data_admissible_function_sieve.mono (D' := 2 ^ (n + 1) * D + (2 ^ (n + 1) - 1) * (50 * S₁ ^ 6 * Real.log S))
        (o' := 2 ^ (n + 1) * o + (2 ^ (n + 1) - 1) * (70 * radius_val))
        (ε' := 2 ^ (n + 1) * ε + (2 ^ (n + 1) - 1) * (4 * o₁ sc))
        (le_of_eq (by rw [pow_succ]; ring)) h_eventually_bound_2 (le_of_eq (by rw [pow_succ]; ring))
        (le_of_eq (by rw [pow_succ]; ring)) s₂
      refine ⟨s₃, fun δ hδ => ?_⟩
      rw [hs₃]
      exact mono_in_U_delta (le_of_eq (by push_cast; ring)) (le_of_eq (by rw [pow_succ]; ring))
        (hs₂ lo _ _ (hs₁ _ (hsn δ hδ)))
  obtain ⟨sf, approximation_bound_transfer⟩ := key h₀ le_rfl (e - 2 * j * h₀) rfl
  have h_one_le_two_pow : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  obtain ⟨sg, hsg⟩ := approximation_data_admissible_function_sieve.mono
    (D' := 2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S))
    (R' := 2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + radius_val))
    (o' := 2 ^ h₀ * (o + 70 * radius_val)) (ε' := 2 ^ h₀ * (ε + 4 * o₁ sc))
    (by linarith) (by linarith [h_poly_coeff_nonneg h₀]) (by linarith) (by linarith) sf
  refine ⟨sg, fun δ hδ => ?_⟩
  rw [hsg]
  exact mono_in_U_delta le_rfl (by linarith) (approximation_bound_transfer δ hδ)

end spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools
