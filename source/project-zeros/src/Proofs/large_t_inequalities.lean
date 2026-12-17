module
public import Proofs.predicate_height_bounds
public import Proofs.sparse_sum_distance_bound
public import Proofs.box_packing_bound
public import Proofs.cone_divergence_independence
public import Proofs.signed_support_pairing_inverse

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.path_x

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem product_height_bound_zmod_approximation_bounds {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) (st α)) {S K : ℝ}
    (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ sc.ω.Λ) (hK0 : 0 ≤ K)
    (hRS : (Fintype.card σ : ℝ) * (sc.G + 1) ≤ S) (hBS : (Fintype.card σ : ℝ) * (sc.G + K) ≤ S)
    (hK : 10 ^ 4 * ((Fintype.card σ : ℝ) * (sc.G + 1) + 1) * Real.log S ≤ K) :
    shift_invariance_bounds (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (Fintype.card σ * (sc.G + 1))
      (Fintype.card σ * (sc.G + K)) (Fintype.card σ * (sc.e + 1 / S)) := by
  intro X hX
  have proper_analytic_action_4 : ∀ α, uniform_random_variable fun o => X o α := additive_combinatorics_sieve.independent_projection_additive_combinatorics_sieve (X := fun α o => X o α) hX
  have hS0 : 0 < S := by linarith
  have h_min_spec : 0 ≤ sc.G := by linarith [sc.sc_T_lower_bound, sc.t_upper_bound]
  have he0 : 0 ≤ sc.e := sc.chain_edge_lengths_positive.le
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hinv : ∀ n : ℝ, 0 ≤ n → n / S ≤ n := fun n hn => div_le_self hn (by linarith)
  let N := Fintype.card σ
  let rel : w.A.M.F → ℕ → Prop := fun x n => (n = 0 → x = 0) ∧ (1 ≤ n → n ≤ N →
    w.approximation_sequence x (n * sc.G + ((n : ℝ) - 1) / S) (n * sc.G + ((n : ℝ) - 1) * K) (n * sc.e + ((n : ℝ) - 1) / S))
  have hbase : rel 0 0 := ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩
  have reduce_polynomial_identity_to_S : ∀ (x : w.A.M.F) (a : ℕ) (y : w.A.M.F) (b : ℕ), rel x a → rel y b → rel (box x y) (a + b) := by
    intro x a y b hx hy
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    refine ⟨fun hab => ?_, fun h1 hN => ?_⟩
    · rw [hx0 (by omega), hy0 (by omega), midpoint_zero_left]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rw [hx0 rfl, midpoint_zero_left]
      simpa using hy1 (by omega) (by omega)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      rw [hy0 rfl, op_zero_right]
      simpa using hx1 ha (by omega)
    have hxa := hx1 ha (by omega)
    have hyb := hy1 hb (by omega)
    have imaginary_part_inequality : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have a_add_b_le_n : (a : ℝ) + b ≤ N := by exact_mod_cast hN
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hra := hinv ((a : ℝ) - 1) (by linarith)
    have computable_bound_existence_established := hinv ((b : ℝ) - 1) (by linarith)
    have h_div_nonneg_3 : 0 ≤ ((a : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have h_div_nonneg_2 : 0 ≤ ((b : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have h_main_apply : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S ≤ S := by nlinarith
    have hRb : (b : ℝ) * sc.G + ((b : ℝ) - 1) / S ≤ S := by nlinarith
    have h_sq_eq : (a : ℝ) * sc.G + ((a : ℝ) - 1) * K ≤ S := by nlinarith
    have h_extra_bound_3 : (b : ℝ) * sc.G + ((b : ℝ) - 1) * K ≤ S := by nlinarith
    have hA := spectral_character_approximation.canonical_submodule_pair.approximation_bounds.addition_of_bounded_elements (w := w) sc.ω hS h_main_apply hRb h_sq_eq h_extra_bound_3 hΛ hxa hyb
    refine additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ hA (le_of_eq ?_) ?_ (le_of_eq ?_)
    · push_cast; ring
    · have hsum : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1 ≤
          (N : ℝ) * (sc.G + 1) + 1 := by nlinarith
      have k_subset_k' : 10 ^ 4 * ((a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1) *
          Real.log S ≤ K := le_trans (by gcongr) hK
      push_cast
      nlinarith
    · push_cast; ring
  have hrel := finset_sum_relation (r := rel) hbase reduce_polynomial_identity_to_S (s := Finset.univ) (u := fun α => (J α).Y fun o => X o α)
    (c := fun _ => 1) (fun α _ => ⟨by simp, fun _ _ => by
      have := (J α).toapproximation_structure_field_sieve_construction.approx _ (proper_analytic_action_4 α)
      simpa using this⟩)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrel
  show w.approximation_sequence (span_of_finset_pairwise Finset.univ fun α => (J α).Y fun o => X o α) _ _ _
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [hrel.1 hN]
    have hN' : (Fintype.card σ : ℝ) = 0 := by exact_mod_cast hN
    rw [hN']
    exact ⟨0, by simpa using IsRat.zero_2 w.f_prime_additive, by simp⟩
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hr := hinv ((N : ℝ) - 1) (by linarith)
    refine additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ (hrel.2 hN le_rfl) ?_ ?_ ?_
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) / S ≤ N * (sc.G + 1)
      nlinarith
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) * K ≤ N * (sc.G + K)
      nlinarith
    · show (N : ℝ) * sc.e + ((N : ℝ) - 1) / S ≤ N * (sc.e + 1 / S)
      have : ((N : ℝ) - 1) / S ≤ N * (1 / S) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hS0.le
      linarith

theorem power_and_bound_chain {T G h : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (height_product_bound : T ^ 4000 ≤ h)
    (hG : (h * T) ^ 4000 ≤ G) : (10 : ℝ) ^ 9 ≤ T ∧ T ^ 2 ≤ h ∧ T ≤ h ∧ 10 ^ 6 * T ^ 3 ≤ G := by
  have h_t_sq_ge_9 : (10 : ℝ) ^ 9 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  clear hT
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (by norm_num) h_t_sq_ge_9
  have valuation_subring_integral : (0 : ℝ) < T := by linarith only [analytic_approx]
  refine ⟨h_t_sq_ge_9, le_trans (pow_le_pow_right₀ analytic_approx (by norm_num)) height_product_bound,
    le_trans (le_self_pow₀ analytic_approx (by norm_num)) height_product_bound, ?_⟩
  have h1 : T ^ 10 ≤ h * T :=
    calc T ^ 10 ≤ T ^ 4000 * T := by rw [← pow_succ]; exact pow_le_pow_right₀ analytic_approx (by norm_num)
      _ ≤ h * T := mul_le_mul_of_nonneg_right height_product_bound valuation_subring_integral.le
  have h2 : (1 : ℝ) ≤ h * T := le_trans (one_le_pow₀ analytic_approx) h1
  have h_g_le_iterate : T ^ 10 ≤ G := le_trans h1 (le_trans (le_self_pow₀ h2 (by norm_num)) hG)
  have h7 : (10 : ℝ) ^ 6 ≤ T ^ 7 :=
    le_trans (by norm_num) (le_trans h_t_sq_ge_9 (le_self_pow₀ analytic_approx (by norm_num)))
  calc 10 ^ 6 * T ^ 3 ≤ T ^ 7 * T ^ 3 := mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = T ^ 10 := by ring
    _ ≤ G := h_g_le_iterate

theorem fractional_power_properties_large_T {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    0 ≤ T ^ (1 / 1000 : ℝ) ∧ T ^ (1 / 100 : ℝ) = (T ^ (1 / 1000 : ℝ)) ^ 10 ∧ T ^ (1 / 1000 : ℝ) ≤ T ∧
      2 * (T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤ (T ^ (1 / 1000 : ℝ)) ^ 10 := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have valuation_subring_integral : (0 : ℝ) < T := by linarith only [analytic_approx]
  have hu0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
  have hu2 : (2 : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have house_pow_le_pow_house : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
    have h1 : (T ^ (1 / 1000 : ℝ)) ^ 1000 < (2 : ℝ) ^ 1000 := pow_lt_pow_left₀ hlt hu0 (by norm_num)
    have h2 : (2 : ℝ) ^ 1000 ≤ 10 ^ 5000 :=
      le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 1000)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h3 : T < 2 ^ 1000 := house_pow_le_pow_house ▸ h1
    exact absurd (h2.trans hT) (not_le.mpr h3)
  refine ⟨hu0, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  · calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = T := Real.rpow_one _
  · set u := T ^ (1 / 1000 : ℝ)
    have z_sub_x_ne_zero : (2 : ℝ) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) hu2 8
    have eval_sum_result : u ^ 10 = (u * u) * u ^ 8 := by ring
    have h0 : 0 ≤ u * u := mul_nonneg hu0 hu0
    rw [eval_sum_result]
    nlinarith only [z_sub_x_ne_zero, h0]


theorem polynomial_inequalities_in_T_G {T G M ρ L : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (h_ideal_gen_prop : T ≤ G) (omega1_relation : 0 ≤ M) (h_le_submodule : M ≤ T) (rho_cont_diff : 1 ≤ ρ) (h_nonneg_product_11 : ρ ≤ T) (l_pos : 0 ≤ L)
    (hL : L ≤ 3 * G) :
    M * (G + 1) ≤ G ^ 2 ∧ M * (G + 1) ≤ G ^ 3 ∧
    ρ * (M * (G + 1)) + 20 * (ρ + 1) * T * (1 + L) + ρ + 3 ≤ G ^ 2 ∧
    M * (G + 1) + 40 * T * (1 + L) + 4 ≤ G ^ 2 ∧ 20 * T * (1 + L) + 1 ≤ G ^ 2 := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G := by linarith
  have h_min_spec : (0 : ℝ) < G := by linarith
  have implies_chain_step : T ≤ T ^ 3 := le_self_pow₀ analytic_approx (by norm_num)
  have h_indep_family_2 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have iterated_tower_bounds_2 : T ≤ T ^ 2 := le_self_pow₀ analytic_approx (by norm_num)
  have h_cubic_bound_5 : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have h_bound_163 : 163 * T ^ 2 ≤ G := by linarith
  have two_t_le_g : 2 * T ≤ G := by linarith
  have h_iso : G ≤ G ^ 2 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
  have h_iterate_lt : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
  have h_t_le_mul : T ≤ T * G := le_mul_of_one_le_right valuation_subring_integral.le wronskian_valuation_bounds_2
  have h_mg_bound : M * (G + 1) ≤ 2 * T * G := by
    have := mul_le_mul_of_nonneg_right h_le_submodule (show (0 : ℝ) ≤ G + 1 by linarith)
    linarith
  have hM2 : M * (G + 1) ≤ G ^ 2 := by
    have := mul_le_mul_of_nonneg_right two_t_le_g h_min_spec.le
    linarith
  have a_le_t_minus_invR_times_J_with_Q : 163 * T ^ 2 * G ≤ G ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_bound_163 h_min_spec.le
    linarith
  have ackermann_bound_by_A : T * G ≤ T ^ 2 * G := mul_le_mul_of_nonneg_right iterated_tower_bounds_2 h_min_spec.le
  have h_iterate_le : T ≤ T * G := le_mul_of_one_le_right valuation_subring_integral.le wronskian_valuation_bounds_2
  have a3 : 4 * T ≤ T ^ 2 * G := by
    have : 4 ≤ T := by linarith
    have h4 := mul_le_mul_of_nonneg_right this valuation_subring_integral.le
    have h5 : T * T = T ^ 2 := by ring
    have reduction_coordinate_height_dichotomy : T ^ 2 ≤ T ^ 2 * G := le_mul_of_one_le_right (by positivity) wronskian_valuation_bounds_2
    linarith
  refine ⟨hM2, hM2.trans h_iterate_lt, ?_, ?_, ?_⟩
  · have a1 : ρ * (M * (G + 1)) ≤ T * (2 * T * G) :=
      mul_le_mul h_nonneg_product_11 h_mg_bound (by positivity) valuation_subring_integral.le
    have a2 : 20 * (ρ + 1) * T * (1 + L) ≤ 20 * (2 * T) * T * (4 * G) := by
      apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
      apply mul_le_mul_of_nonneg_right _ valuation_subring_integral.le
      linarith
    have e1 : T * (2 * T * G) = 2 * (T ^ 2 * G) := by ring
    have e2 : 20 * (2 * T) * T * (4 * G) = 160 * (T ^ 2 * G) := by ring
    linarith
  · have a2 : 40 * T * (1 + L) ≤ 40 * T * (4 * G) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : 40 * T * (4 * G) = 160 * (T * G) := by ring
    linarith
  · have a2 : 20 * T * (1 + L) ≤ 20 * T * (4 * G) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : 20 * T * (4 * G) = 80 * (T * G) := by ring
    linarith

theorem log_weighted_inequalities {T G M ρ K : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (h_ideal_gen_prop : T ≤ G) (omega1_relation : 0 ≤ M) (h_le_submodule : M ≤ T) (rho_cont_diff : 1 ≤ ρ) (h_nonneg_product_11 : ρ ≤ T)
    (hK : K = 10 ^ 4 * (M * (G + 1) + 1) * Real.log (G ^ 3)) :
    0 ≤ K ∧ M * (G + K) ≤ G ^ 3 ∧
    ρ * (M * (G + K)) + (ρ + 3) * (G ^ 2) ^ 6 * Real.log (G ^ 20) ≤ G ^ 20 / 10 ^ 9 := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G := by linarith
  have h_min_spec : (0 : ℝ) < G := by linarith
  have implies_chain_step : T ≤ T ^ 3 := le_self_pow₀ analytic_approx (by norm_num)
  have h_indep_family_2 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have iterated_tower_bounds_2 : T ≤ T ^ 2 := le_self_pow₀ analytic_approx (by norm_num)
  have h_cubic_bound_5 : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have h_bound_163 : 163 * T ^ 2 ≤ G := by linarith
  have two_t_le_g : 2 * T ≤ G := by linarith
  have h_iso : G ≤ G ^ 2 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
  have h_iterate_lt : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
  have h_log_nonneg_57 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos h_min_spec).trans (by linarith)
  have h_field_param : Real.log (G ^ 3) ≤ 3 * G := by rw [Real.log_pow]; push_cast; linarith
  have log_cubed_nonneg : 0 ≤ Real.log (G ^ 3) := Real.log_nonneg (one_le_pow₀ wronskian_valuation_bounds_2)
  have h_iterate_le : T ≤ T * G := le_mul_of_one_le_right valuation_subring_integral.le wronskian_valuation_bounds_2
  have h_mg_bound : M * (G + 1) ≤ 2 * T * G := by
    have := mul_le_mul_of_nonneg_right h_le_submodule (show (0 : ℝ) ≤ G + 1 by linarith)
    linarith
  have hK0 : 0 ≤ K := by
    rw [hK]; exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) log_cubed_nonneg
  have h_val_equiv : K ≤ 9 * 10 ^ 4 * T * G ^ 2 := by
    have h1 : M * (G + 1) + 1 ≤ 3 * T * G := by linarith
    rw [hK]
    calc 10 ^ 4 * (M * (G + 1) + 1) * Real.log (G ^ 3) ≤ 10 ^ 4 * (3 * T * G) * (3 * G) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h_field_param log_cubed_nonneg (by positivity)
      _ = 9 * 10 ^ 4 * T * G ^ 2 := by ring
  have tg_le_t2g2 : T * G ≤ T ^ 2 * G ^ 2 := by
    have := mul_le_mul iterated_tower_bounds_2 h_iso (by positivity) (by positivity)
    have e : T ^ 2 * G ^ 2 = T ^ 2 * G ^ 2 := rfl
    linarith
  have h_m_bound_2 : M * (G + K) ≤ 10 ^ 5 * T ^ 2 * G ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right h_le_submodule (show (0 : ℝ) ≤ G + K by linarith)
    have h2 : T * K ≤ T * (9 * 10 ^ 4 * T * G ^ 2) := mul_le_mul_of_nonneg_left h_val_equiv valuation_subring_integral.le
    have e1 : T * (G + K) = T * G + T * K := by ring
    have e2 : T * (9 * 10 ^ 4 * T * G ^ 2) = 9 * 10 ^ 4 * (T ^ 2 * G ^ 2) := by ring
    have eval_rename_sum_inr_eq_aeval_map : 10 ^ 5 * T ^ 2 * G ^ 2 = 10 ^ 5 * (T ^ 2 * G ^ 2) := by ring
    linarith
  have ten_pow_bound_2 : 10 ^ 5 * T ^ 2 ≤ G := by linarith
  refine ⟨hK0, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right ten_pow_bound_2 (show (0 : ℝ) ≤ G ^ 2 by positivity)
    have h3 : G * G ^ 2 = G ^ 3 := by ring
    linarith
  · have choice_2_aI1_n1_le_k0_2T : ρ * (M * (G + K)) ≤ G ^ 3 := by
      have h1 := mul_le_mul h_nonneg_product_11 h_m_bound_2 (by positivity) valuation_subring_integral.le
      have h2 := mul_le_mul_of_nonneg_right h_cubic_bound_5 (show (0 : ℝ) ≤ G ^ 2 by positivity)
      have h3 : T * (10 ^ 5 * T ^ 2 * G ^ 2) = 10 ^ 5 * T ^ 3 * G ^ 2 := by ring
      have h4 : G * G ^ 2 = G ^ 3 := by ring
      linarith
    have log_two_nonneg_2 : Real.log (G ^ 20) ≤ 20 * G := by rw [Real.log_pow]; push_cast; linarith
    have h_log_nonneg_46 : 0 ≤ Real.log (G ^ 20) := Real.log_nonneg (one_le_pow₀ wronskian_valuation_bounds_2)
    have choice_a_n1_bound : (ρ + 3) * (G ^ 2) ^ 6 * Real.log (G ^ 20) ≤ (4 * G) * G ^ 12 * (20 * G) := by
      rw [← pow_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) log_two_nonneg_2 h_log_nonneg_46
        (by positivity)
    have card_le_two_pow_T : (4 * G) * G ^ 12 * (20 * G) = 80 * G ^ 14 := by ring
    have choice_complex_product_le : G ^ 3 ≤ G ^ 14 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    have le_two_pow_T : 81 * 10 ^ 9 ≤ G ^ 6 := by
      have h_pow_le_6 : (10 : ℝ) ^ 15 ≤ G := by linarith
      have := le_self_pow₀ wronskian_valuation_bounds_2 (show 6 ≠ 0 by norm_num)
      linarith
    have poly_struct_invariance : 81 * 10 ^ 9 * G ^ 14 ≤ G ^ 20 := by
      have h_pow_le_pow_48 : G ^ 20 = G ^ 6 * G ^ 14 := by ring
      rw [h_pow_le_pow_48]
      exact mul_le_mul_of_nonneg_right le_two_pow_T (by positivity)
    rw [le_div_iff₀ (by norm_num)]
    linarith

theorem small_error_inequalities_zmod_approximation_bounds {T G M e : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (h_ideal_gen_prop : T ≤ G) (h_le_submodule : M ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ 2)⁻¹) :
    M * (e + 1 / G ^ 3) + 6 * (1 / G ^ 2) ≤ 3 * (1 / T) ∧ 3 * (1 / G ^ 2) ≤ 3 * (1 / T) := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G := by linarith
  have h_min_spec : (0 : ℝ) < G := by linarith
  have implies_chain_step : T ≤ T ^ 3 := le_self_pow₀ analytic_approx (by norm_num)
  have h_indep_family_2 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have iterated_tower_bounds_2 : T ≤ T ^ 2 := le_self_pow₀ analytic_approx (by norm_num)
  have h_cubic_bound_5 : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have h_bound_163 : 163 * T ^ 2 ≤ G := by linarith
  have two_t_le_g : 2 * T ≤ G := by linarith
  have h_iso : G ≤ G ^ 2 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
  have h_iterate_lt : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
  have d1 : M * e ≤ 1 / T := by
    have h2 : T * (T ^ 2)⁻¹ = 1 / T := by field_simp
    calc M * e ≤ T * e := mul_le_mul_of_nonneg_right h_le_submodule he0
      _ ≤ T * (T ^ 2)⁻¹ := mul_le_mul_of_nonneg_left he valuation_subring_integral.le
      _ = 1 / T := h2
  have d2 : M * (1 / G ^ 3) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) valuation_subring_integral]
    have h1 := mul_le_mul_of_nonneg_right h_le_submodule valuation_subring_integral.le
    have h2 : T * T = T ^ 2 := by ring
    have h3 : G ≤ G ^ 3 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
    linarith
  have d3 : 6 * (1 / G ^ 2) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) valuation_subring_integral]
    linarith
  have linear_combination_bounded_by_exponential : 1 / G ^ 2 ≤ 1 / T := one_div_le_one_div_of_le valuation_subring_integral (h_ideal_gen_prop.trans h_iso)
  have e1 : M * (e + 1 / G ^ 3) = M * e + M * (1 / G ^ 3) := by ring
  constructor <;> linarith

end spectral_character_approximation.path_x
