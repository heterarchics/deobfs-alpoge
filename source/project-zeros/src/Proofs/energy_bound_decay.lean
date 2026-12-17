module

public import Proofs.energy_estimate_sieve
public import Proofs.predicate_height_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

namespace energy_bound_exponential_decay

variable {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : root_continuity_and_factorization Pl h_pl_type σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}

theorem if_characterization (α : σ) (j : ℕ) (c : ℤ) :
    step_indicator_matrix A f α j c = if j < f α c then A else 0 := by
  simp only [step_indicator_matrix, scale_predicate, grid_function_type.exists_J_prime_halved]
  split_ifs <;> simp

theorem up_case (π : Pl) (j : ℕ) (c : ℤ) :
    construct_energy_bound e h η lam A f (e.up π) j c =
      if j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c then A - root_continuity_and_factorization.transform_state h η lam c
      else if j < f (e.up π) c then A else 0 := by
  simp only [construct_energy_bound, root_continuity_and_factorization.conditional_perturbation]
  rw [show e.symm (e.up π) = Sum.inl (π, 0) from e.symm_apply_apply _]
  simp only [if_characterization]
  split_ifs <;> simp_all

theorem lo_case (π : Pl) (j : ℕ) (c : ℤ) :
    construct_energy_bound e h η lam A f (e.lo π) j c =
      if j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c then root_continuity_and_factorization.transform_state h η lam c
      else if j < f (e.lo π) c then A else 0 := by
  simp only [construct_energy_bound, root_continuity_and_factorization.conditional_perturbation]
  rw [show e.symm (e.lo π) = Sum.inl (π, 1) from e.symm_apply_apply _]
  simp only [if_characterization]
  split_ifs <;> simp_all

theorem inr_case (ι : h_pl_type) (j : ℕ) (c : ℤ) :
    construct_energy_bound e h η lam A f (e (Sum.inr ι)) j c = if j < f (e (Sum.inr ι)) c then A else 0 := by
  simp only [construct_energy_bound, root_continuity_and_factorization.conditional_perturbation, Equiv.symm_apply_apply]
  exact if_characterization _ _ _

theorem interval_containment_from_ordering (hH : hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {π : Pl} {c : ℤ}
    (hc : f (e.lo π) c < f (e.up π) c) : k₀ ≤ c ∧ c < k₁ := by
  have hA : A ≠ 0 := by
    intro h0
    have := hH.bound_A_jR_ge_R
    rw [h0] at this
    norm_num at this
  refine (hH.ok (e.up π)).2.2.2 (f (e.lo π) c) c ?_
  rw [if_characterization, if_pos hc]
  exact hA

theorem exponential_decay_bound_at_most_1_9h_over_lambda (hH : hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    (root_continuity_and_factorization.transform_state h η lam c : ℝ) ≤ 1.9 * h / lam := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.good_regime_t_positive
  have hh : 0 < h := lt_of_lt_of_le ht hH.neighborhood_ordering_transitivity
  have is_homogeneous : 0 < lam := by linarith [hH.group_order_times_T_power_bound]
  have hc1 : (c : ℝ) + 1 ≤ k₁ := by
    have := Int.add_one_le_iff.mpr hc
    exact_mod_cast this
  have exp_nilpotent_intertiner : Real.exp ((c + 1) * η) ≤ 1.9 :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc1 hH.h_eta_pos_4.le)) hH.ratio
  unfold root_continuity_and_factorization.transform_state
  rw [Real.coe_toNNReal _ (by positivity)]
  rw [div_le_div_iff_of_pos_right is_homogeneous]
  nlinarith

theorem exponential_decay_bound_at_most_one_eighth (hH : hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    (root_continuity_and_factorization.transform_state h η lam c : ℝ) ≤ 1 / 8 := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.good_regime_t_positive
  have hh : 0 < h := lt_of_lt_of_le ht hH.neighborhood_ordering_transitivity
  have is_homogeneous : 0 < lam := by linarith [hH.group_order_times_T_power_bound]
  have h1 := exponential_decay_bound_at_most_1_9h_over_lambda hH hc
  have h2 : 1.9 * h / lam ≤ 1 / 8 := by
    rw [div_le_iff₀ is_homogeneous]
    linarith [hH.group_order_times_T_power_bound]
  linarith

theorem leq_A_and_one (hH : hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    root_continuity_and_factorization.transform_state h η lam c ≤ A ∧ root_continuity_and_factorization.transform_state h η lam c ≤ 1 := by
  have h1 := exponential_decay_bound_at_most_one_eighth hH hc
  have h2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.bound_A_jR_ge_R
  constructor
  · rw [← NNReal.coe_le_coe]
    linarith
  · rw [← NNReal.coe_le_coe]
    push_cast
    linarith

theorem leq_theta (hH : hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) {θ : ℝ≥0}
    (hθ : 2 * h / lam ≤ θ) : root_continuity_and_factorization.transform_state h η lam c ≤ θ := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.good_regime_t_positive
  have hh : 0 < h := lt_of_lt_of_le ht hH.neighborhood_ordering_transitivity
  have is_homogeneous : 0 < lam := by linarith [hH.group_order_times_T_power_bound]
  have h1 := exponential_decay_bound_at_most_1_9h_over_lambda hH hc
  have h2 : 1.9 * h / lam ≤ 2 * h / lam := by
    rw [div_le_div_iff_of_pos_right is_homogeneous]
    linarith
  rw [← NNReal.coe_le_coe]
  linarith

end energy_bound_exponential_decay

theorem constructed_energy_bound_satisfies_parameter_constraints {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : root_continuity_and_factorization Pl h_pl_type σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (α : σ) :
    (construct_energy_bound e h η lam A f α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  obtain ⟨x, rfl⟩ := e.surjective α
  have hA1 : A ≤ 1 := hH.ack_bound_by_iterate_bounded_complex_field_properties
  have h_result_5 : A ≠ 0 := by
    intro h0
    have := hH.bound_A_jR_ge_R
    rw [h0] at this
    norm_num at this
  rcases x with ⟨π, i⟩ | ι
  · fin_cases i
    · show (construct_energy_bound e h η lam A f (e.up π)).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁
      refine ⟨fun c => antitone_nat_of_succ_le fun j => ?_, fun j c => ?_, fun j c hj => ?_, fun j c kernel_nonzero_2 => ?_⟩
      · rw [energy_bound_exponential_decay.up_case, energy_bound_exponential_decay.up_case]
        have := hH.span_abbrev π c
        split_ifs <;> first | exact le_rfl | exact (by positivity) | exact tsub_le_self | (exfalso; omega)
      · rw [energy_bound_exponential_decay.up_case]
        split_ifs
        · exact tsub_le_self.trans hA1
        · exact hA1
        · exact zero_le_one
      · rw [energy_bound_exponential_decay.up_case]
        have h1 := hH.f_eval_valuation_le_one (e.up π) c
        split_ifs <;> first | rfl | (exfalso; omega)
      · rw [energy_bound_exponential_decay.up_case] at kernel_nonzero_2
        split_ifs at kernel_nonzero_2 with h1 h2
        · exact energy_bound_exponential_decay.interval_containment_from_ordering hH h1.2
        · exact (hH.ok (e.up π)).2.2.2 j c (by rw [energy_bound_exponential_decay.if_characterization, if_pos h2]; exact h_result_5)
        · exact absurd rfl kernel_nonzero_2
    · show (construct_energy_bound e h η lam A f (e.lo π)).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁
      refine ⟨fun c => antitone_nat_of_succ_le fun j => ?_, fun j c => ?_, fun j c hj => ?_, fun j c kernel_nonzero_2 => ?_⟩
      · rw [energy_bound_exponential_decay.lo_case, energy_bound_exponential_decay.lo_case]
        have := hH.span_abbrev π c
        have hφA : f (e.lo π) c < f (e.up π) c → root_continuity_and_factorization.transform_state h η lam c ≤ A :=
          fun hc => (energy_bound_exponential_decay.leq_A_and_one hH (energy_bound_exponential_decay.interval_containment_from_ordering hH hc).2).1
        split_ifs <;> first | exact le_rfl | exact (by positivity) | exact hφA (by omega) | (exfalso; omega)
      · rw [energy_bound_exponential_decay.lo_case]
        split_ifs with h1
        · exact (energy_bound_exponential_decay.leq_A_and_one hH (energy_bound_exponential_decay.interval_containment_from_ordering hH h1.2).2).2
        · exact hA1
        · exact zero_le_one
      · rw [energy_bound_exponential_decay.lo_case]
        have h1 := hH.f_eval_valuation_le_one (e.up π) c
        have h2 := (hH.span_abbrev π c).1
        split_ifs <;> first | rfl | (exfalso; omega)
      · rw [energy_bound_exponential_decay.lo_case] at kernel_nonzero_2
        split_ifs at kernel_nonzero_2 with h1 h2
        · exact energy_bound_exponential_decay.interval_containment_from_ordering hH h1.2
        · exact (hH.ok (e.lo π)).2.2.2 j c (by rw [energy_bound_exponential_decay.if_characterization, if_pos h2]; exact h_result_5)
        · exact absurd rfl kernel_nonzero_2
  · have fiber_product_construction : construct_energy_bound e h η lam A f (e (Sum.inr ι)) = step_indicator_matrix A f (e (Sum.inr ι)) := by
      funext j c
      rw [energy_bound_exponential_decay.inr_case, energy_bound_exponential_decay.if_characterization]
    rw [fiber_product_construction]
    exact hH.ok _

theorem cap_threshold_counting_function_identity {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : root_continuity_and_factorization Pl h_pl_type σ}
    {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {θ : ℝ≥0} (hθ : 2 * h / lam ≤ θ) (hA : 2 * θ ≤ A) :
    cap_threshold (A - 2 * θ) (subtract_threshold_admissible_function_sieve θ (construct_energy_bound e h η lam A f)) = step_indicator_matrix (A - 2 * θ) f := by
  have h_theta_bound_3 : θ ≤ 2 * θ := le_mul_of_one_le_left (by positivity) one_le_two
  have hmid : A - 2 * θ ≤ A - θ := tsub_le_tsub_left h_theta_bound_3 A
  funext α j c
  obtain ⟨x, rfl⟩ := e.surjective α
  simp only [cap_threshold, subtract_threshold_admissible_function_sieve]
  rw [energy_bound_exponential_decay.if_characterization]
  rcases x with ⟨π, i⟩ | ι
  · fin_cases i
    · show min (construct_energy_bound e h η lam A f (e.up π) j c - θ) (A - 2 * θ) =
        if j < f (e.up π) c then A - 2 * θ else 0
      rw [energy_bound_exponential_decay.up_case]
      by_cases hs : j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c
      · rw [if_pos hs, if_pos (by omega)]
        have hφ := energy_bound_exponential_decay.leq_theta hH (energy_bound_exponential_decay.interval_containment_from_ordering hH hs.2).2 hθ
        refine min_eq_right ?_
        rw [tsub_tsub, two_mul]
        exact tsub_le_tsub_left (by gcongr : root_continuity_and_factorization.transform_state h η lam c + θ ≤ θ + θ) A
      · rw [if_neg hs]
        by_cases hj : j < f (e.up π) c
        · rw [if_pos hj, if_pos hj]
          exact min_eq_right hmid
        · rw [if_neg hj, if_neg hj, zero_tsub]
          exact min_eq_left (by positivity)
    · show min (construct_energy_bound e h η lam A f (e.lo π) j c - θ) (A - 2 * θ) =
        if j < f (e.lo π) c then A - 2 * θ else 0
      rw [energy_bound_exponential_decay.lo_case]
      by_cases hs : j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c
      · rw [if_pos hs, if_neg (by omega)]
        have hφ := energy_bound_exponential_decay.leq_theta hH (energy_bound_exponential_decay.interval_containment_from_ordering hH hs.2).2 hθ
        rw [tsub_eq_zero_of_le hφ]
        exact min_eq_left (by positivity)
      · rw [if_neg hs]
        by_cases hj : j < f (e.lo π) c
        · rw [if_pos hj, if_pos hj]
          exact min_eq_right hmid
        · rw [if_neg hj, if_neg hj, zero_tsub]
          exact min_eq_left (by positivity)
  · rw [energy_bound_exponential_decay.inr_case]
    by_cases hj : j < f (e (Sum.inr ι)) c
    · rw [if_pos hj, if_pos hj]
      exact min_eq_right hmid
    · rw [if_neg hj, if_neg hj, zero_tsub]
      exact min_eq_left (by positivity)

end spectral_character_approximation.canonical_submodule_pair

