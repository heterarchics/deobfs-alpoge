module

public import Proofs.le_act_box_mod_quotient
public import Proofs.box_correction_coefficient
public import Proofs.entropy_w_function_bounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions

private theorem eval_bound_by_two_times_Q {σ Pl h_pl_type : Type} (e : root_continuity_and_factorization Pl h_pl_type σ) {a : ℕ} (ha : a ≤ 2) (Q : σ → ℕ) (α : σ) :
    e.rescale_modulus a Q α ≤ 2 * Q α := by
  unfold root_continuity_and_factorization.rescale_modulus
  rcases e.symm α with ⟨π, i⟩ | i
  · simp only
    split_ifs
    · exact Nat.mul_le_mul_right _ ha
    · exact (Nat.div_le_self _ _).trans (by omega)
  · simp only
    omega

private theorem box_card_log_bound {σ : Type} [Fintype σ] [DecidableEq σ] (M : σ → ℕ) [∀ α, NeZero (M α)] (C : ℝ)
    (hC : ∀ α, Real.log (M α) ≤ C) : Real.log (Fintype.card (Box M)) ≤ Fintype.card σ * C := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod]
  · calc ∑ α, Real.log (Fintype.card (ZMod (M α)) : ℕ) = ∑ α, Real.log (M α) := by simp [ZMod.card]
      _ ≤ ∑ _α : σ, C := Finset.sum_le_sum fun α _ => hC α
      _ = Fintype.card σ * C := by simp
  · intro α _
    simp [ZMod.card, NeZero.ne]

private theorem mutual_info_fano_monotone_in_x {x x' T : ℝ} (h0 : 0 ≤ x) (h : x ≤ x') (h' : x' ≤ 1 / 2) (hT : 0 ≤ T) :
    entropy_growth_bound x T ≤ entropy_growth_bound x' T := by
  unfold entropy_growth_bound
  apply Real.sqrt_le_sqrt
  have hb := Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h
  nlinarith


theorem main_equidistribution_bound_main_equidistribution_and_entropy_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_pl_type] {e : root_continuity_and_factorization Pl h_pl_type σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.rescale_modulus a q α)] [∀ α, NeZero (e.rescale_modulus a Q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (h_log_deriv : e.parameter_constraints_modular_lift_approximations a Q) (main_implication_one_holds_number_theoretic_transfer : a ≤ 2)
    (hT : zmod_equidistribution_main.sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (term_odirzr : 1 ≤ Hn) (sieve_nonzero_cond : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (left_kernel_of_one_minus_eps : 4 ≤ J)
    (h_bound_71 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.field_sieve_data sc (e.rescale_modulus a Q α) (st' α)) (h_approx_cond_12 : ∀ π, w.field_sieve_data sc (Q (e.lo π)) (st' (e.lo π))) (Z : approximation_data_field_sieve_construction w (Box q)) :
    Le (fun b c => box_add_at_index e 1 (fun π => -box_diff_mod_quotient e a b c π) b)
      (perturbed_element_construction 1 e.zero_at_special_indices (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
      (perturbed_element_construction 1 e.zero_at_special_indices (perturbed_element_construction 1 (e.inverse_sign_indicator a wi) (preimage_2 (e.ex a wi) (e.box_lifting_is_valid ha wi) Z)))
      (zmod_equidistribution_main.sieve_decay_power sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  have imaginary_part_inequality : 1 ≤ a := ha.1
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have h_t_le_pow : sc.T ≤ sc.T ^ 10 := le_self_pow₀ analytic_approx (by norm_num)
  refine ⟨fun d => ?_, fun A X h_mul_le_16 => ?_⟩
  · refine Function.bijective_iff_has_inverse.mpr
      ⟨fun b => box_add_at_index e 1 (fun π => box_diff_mod_quotient e a b d π) b, fun b => ?_, fun b => ?_⟩
    · simp only [coefficient_invariance_under_shift, box_shift_operations.box_shift_compose]
      convert box_shift_operations.box_shift_zero e b using 2
      funext π
      simp
    · simp only [coefficient_invariance_under_shift, box_shift_operations.box_shift_compose]
      convert box_shift_operations.box_shift_zero e b using 2
      funext π
      simp
  ·
    have h_le_submodule : ∀ π, sc.T ^ 10 ≤ (e.rescale_modulus a Q (e.lo π) : ℝ) := by
      intro π
      have hq : e.rescale_modulus a Q (e.lo π) = Q (e.lo π) / a := by simp [root_continuity_and_factorization.rescale_modulus, box_shift_operations.symm_lo_eq_inl]
      have haq : a ≤ q (e.lo π) := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (ha.2 π)
      have ha0 : (0 : ℝ) < a := by exact_mod_cast imaginary_part_inequality
      rw [hq, Nat.cast_div (h_log_deriv.2 π) ha0.ne', le_div_iff₀ ha0]
      have h1 := hQ (e.lo π)
      have h2 : (a : ℝ) ≤ q (e.lo π) := by exact_mod_cast haq
      nlinarith
    have h_matroid_closure_3 : ∀ π, 4 ≤ e.rescale_modulus a Q (e.lo π) := by
      intro π
      have : (4 : ℝ) ≤ e.rescale_modulus a Q (e.lo π) := by linarith [h_le_submodule π]
      exact_mod_cast this
    have he0 : 0 ≤ sc.e := sc.chain_edge_lengths_positive.le
    have g_nonzero_tau : 0 ≤ sc.τ := sc.tau_positive_2.le
    have hx' : 2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ ≤ 1 / 2 := by
      have hi : (sc.T ^ 10)⁻¹ ≤ 1 / 100 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h_ramification_tower : sc.e / sc.T ≤ 1 / 100 := by
        have h1 : sc.e ≤ 1 / sc.T := sc.linear_log_cubic_bound
        have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_sc_lower_bound
        exact (div_le_self he0 analytic_approx).trans (h1.trans h2)
      have hτ : sc.τ ≤ 1 / 100 :=
        sc.tau_le_bound_2.trans ((pow_le_of_le_one (by positivity) (h_ramification_tower.trans (by norm_num)) (by norm_num)).trans h_ramification_tower)
      linarith
    have hδ : ∀ π, 50 * sc.e + 20 * entropy_growth_bound (2 * (1 / (e.rescale_modulus a Q (e.lo π) : ℝ)) + 2 * sc.τ) sc.T ≤
        50 * sc.e + 20 * entropy_growth_bound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := by
      intro π
      have omega1_relation : (0 : ℝ) < sc.T ^ 10 := by positivity
      have hinv : 1 / (e.rescale_modulus a Q (e.lo π) : ℝ) ≤ (sc.T ^ 10)⁻¹ := by
        rw [one_div]; exact inv_anti₀ omega1_relation (h_le_submodule π)
      have := mutual_info_fano_monotone_in_x (x := 2 * (1 / (e.rescale_modulus a Q (e.lo π) : ℝ)) + 2 * sc.τ) (by positivity)
        (by linarith) hx' valuation_subring_integral.le (T := sc.T)
      linarith
    obtain ⟨y, hy0, h_root, h_pow_eq_5, integrality_result, -⟩ := exists_root_with_inverse_property sc hT
    have h_y_exists_2 : (Fintype.card σ : ℝ) ≤ y := hσ.trans integrality_result
    have h_log_eq : ∀ α, Real.log (2 * Q α : ℕ) ≤ 1 + y := by
      intro α
      have h_log_height_nonneg_2 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      push_cast
      rw [Real.log_mul (by norm_num) h_log_height_nonneg_2.ne']
      have linear_le_tower : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith [pair_second_component α]
    have h_mem_3 : ∀ α, q α ≤ Q α := by
      intro α
      have h1 := hQ α
      have h2 : (q α : ℝ) ≤ Q α := by nlinarith [(Nat.cast_nonneg (q α) : (0 : ℝ) ≤ q α)]
      exact_mod_cast h2
    have h_log_nonneg_16 : ∀ (P : σ → ℕ) [∀ α, NeZero (P α)], (∀ α, P α ≤ 2 * Q α) → ∀ α, Real.log (P α) ≤ 1 + y := by
      intro P _ hP α
      refine le_trans (Real.log_le_log ?_ ?_) (h_log_eq α)
      · exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      · exact_mod_cast hP α
    have hH : H (shifted_pair (fun o => e.zero_at_special_indices (A o)) (fun o => e.zero_at_special_indices (X o))) ≤ sc.G := by
      have hloc : Loc (shifted_pair (fun o => e.zero_at_special_indices (A o)) (fun o => e.zero_at_special_indices (X o))) :=
        modular_update_probability.loc_pair_fst_snd h_mul_le_16.1 h_mul_le_16.1 (fun c _ => (e.zero_at_special_indices c.1, e.zero_at_special_indices c.2))
      refine (entropy_upper_bound_log_card hloc).trans ?_
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have h1 := box_card_log_bound (e.rescale_modulus a Q) (1 + y) (h_log_nonneg_16 _ (fun α => eval_bound_by_two_times_Q e main_implication_one_holds_number_theoretic_transfer Q α))
      have h2 := box_card_log_bound (e.rescale_modulus a q) (1 + y)
        (h_log_nonneg_16 _ (fun α => (eval_bound_by_two_times_Q e main_implication_one_holds_number_theoretic_transfer q α).trans (by have := h_mem_3 α; omega)))
      have hyT : 4 * y ^ 2 ≤ sc.T := by
        have hy1 : (1 : ℝ) ≤ y := by linarith
        have h_one_le_pow_12 : y ≤ y ^ 7 := le_self_pow₀ hy1 (by norm_num)
        have h_pow_split : y ^ 9 = y ^ 2 * y ^ 7 := by ring
        rw [← h_pow_eq_5, h_pow_split]
        have hy2 : (0 : ℝ) ≤ y ^ 2 := by positivity
        nlinarith
      have hc0 : (0 : ℝ) ≤ Fintype.card σ := by positivity
      nlinarith [sc.t_upper_bound]
    obtain ⟨-, hd⟩ := corrected_box_distance_bound e J' (perturbed_element_construction 1 (e.inverse_sign_indicator a wi) (preimage_2 (e.ex a wi) (e.box_lifting_is_valid ha wi) Z)) imaginary_part_inequality
      (A := A) (X := X) h_mul_le_16 h_matroid_closure_3 hδ hH Finset.univ
    have h_sum_elim_eq : (fun o => partial_box_correction e a Finset.univ (A o) (X o)) =
        fun o => box_add_at_index e 1 (fun π => -box_diff_mod_quotient e a (A o) (X o) π) (A o) :=
      funext fun o => full_correction_expansion e a (A o) (X o)
    rw [h_sum_elim_eq, Finset.card_univ] at hd
    have hPl : Fintype.card Pl ≤ Fintype.card σ :=
      Fintype.card_le_of_injective (fun π => e.lo π) (fun _ _ h => box_shift_operations.lo_injective e h)
    exact hd.trans (linear_bound_involving_sqrt_m sc hT hPl Fintype.card_pos hσ)

end spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds
