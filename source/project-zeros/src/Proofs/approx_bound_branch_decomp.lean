module

public import Proofs.box_surjectivity_constructions
public import Proofs.energy_estimate_sieve
public import Proofs.admissible_parameters
public import Proofs.sieve_exponential_sum_identities
public import Proofs.cone_evaluation_bounds_2
public import Proofs.cone_relation_decomposition
public import Proofs.eval_transvection_distance
public import Proofs.entropy_interval_bounds
public import Proofs.shifted_convolution_lifts
public import Proofs.cone_line_nondegeneracy
public import Proofs.norm_transfer_embedding
public import Proofs.step_function_evaluation
public import Proofs.energy_bound_decay

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.cone_approximation_bounds_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions

variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]


theorem of_eval_2 (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η μ : ℝ} (hμ : 0 < μ) (α : σ) (j : ℕ) :
    approx_bound_fn h η (step_indicator_matrix A f) α j μ = A * (if j < f α (⌈Real.log (μ / h) / η⌉ - 1) then 1 else 0) := by
  simp only [approx_bound_fn, grid_function_type.iterative_join, hμ, ↓reduceIte, step_indicator_matrix, scale_predicate, grid_function_type.exists_J_prime_halved]

theorem zero_case_nonpositive_mu (P : σ → grid_function_type) {h η μ : ℝ} (hμ : μ ≤ 0) (α : σ) (j : ℕ) : approx_bound_fn h η P α j μ = 0 := by
  simp [approx_bound_fn, grid_function_type.iterative_join, not_lt.2 hμ]

theorem upper_branch_decomposition (e : root_continuity_and_factorization Pl h_pl_type σ) (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η lam μ : ℝ} (hμ : 0 < μ) (π : Pl) (j : ℕ) :
    approx_bound_fn h η (construct_energy_bound e h η lam A f) (e.up π) j μ =
      if j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧ f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
      then approx_bound_fn h η (step_indicator_matrix A f) (e.up π) j μ - root_continuity_and_factorization.transform_state h η lam (⌈Real.log (μ / h) / η⌉ - 1)
      else approx_bound_fn h η (step_indicator_matrix A f) (e.up π) j μ := by
  simp only [approx_bound_fn, grid_function_type.iterative_join, hμ, ↓reduceIte, construct_energy_bound, root_continuity_and_factorization.conditional_perturbation, root_continuity_and_factorization.up, Equiv.symm_apply_apply]

theorem lower_branch_decomposition (e : root_continuity_and_factorization Pl h_pl_type σ) (A : ℝ≥0) (f : σ → ℤ → ℕ) {h η lam μ : ℝ} (hμ : 0 < μ) (π : Pl) (j : ℕ) :
    approx_bound_fn h η (construct_energy_bound e h η lam A f) (e.lo π) j μ =
      if j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧ f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
      then approx_bound_fn h η (step_indicator_matrix A f) (e.lo π) j μ + root_continuity_and_factorization.transform_state h η lam (⌈Real.log (μ / h) / η⌉ - 1)
      else approx_bound_fn h η (step_indicator_matrix A f) (e.lo π) j μ := by
  simp only [approx_bound_fn, grid_function_type.iterative_join, hμ, ↓reduceIte, construct_energy_bound, root_continuity_and_factorization.conditional_perturbation, root_continuity_and_factorization.lo, Equiv.symm_apply_apply]
  rfl


theorem exp_grid_bracket {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  set x := Real.log (μ / h) / η with hx
  have h1 : ((⌈x⌉ - 1 : ℤ) : ℝ) < x := by
    push_cast; linarith [Int.ceil_lt_add_one x]
  have h2 : x ≤ ((⌈x⌉ - 1 : ℤ) : ℝ) + 1 := by
    push_cast; linarith [Int.le_ceil x]
  have obtain_component : 0 < μ / h := div_pos hμ hh
  have hl : Real.log (μ / h) = x * η := by rw [hx]; field_simp
  constructor
  · have : ((⌈x⌉ - 1 : ℤ) : ℝ) * η < Real.log (μ / h) := by rw [hl]; exact mul_lt_mul_of_pos_right h1 hη
    have := Real.exp_lt_exp.2 this
    rw [Real.exp_log obtain_component] at this
    rw [lt_div_iff₀ hh] at this
    linarith
  · have : Real.log (μ / h) ≤ (((⌈x⌉ - 1 : ℤ) : ℝ) + 1) * η := by rw [hl]; exact mul_le_mul_of_nonneg_right h2 hη.le
    have := Real.exp_le_exp.2 this
    rw [Real.exp_log obtain_component, div_le_iff₀ hh] at this
    linarith

theorem normalized_gap_bounds {h η μ H lam : ℝ} (hh : 0 < h) (hη : 0 < η) (one_le_h : H * Real.exp (-η) < μ) (h_coeff_vanishes_2 : μ ≤ H)
    (h_height_le : H ≤ 1.9 * h) (is_homogeneous : 16 * h ≤ lam) : 0 ≤ (H - μ) / lam ∧ (H - μ) / lam ≤ η / 4 := by
  have h_lam_nonneg : 0 < lam := by linarith
  have he : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have not_bounded_algebraic_dep : Real.exp (-η) < 1 := by
    have := Real.exp_lt_exp.2 (show -η < 0 by linarith)
    rwa [Real.exp_zero] at this
  have h_alg_indep_apply : 0 ≤ H := by nlinarith [Real.exp_pos (-η)]
  constructor
  · exact div_nonneg (by linarith) h_lam_nonneg.le
  · rw [div_le_iff₀ h_lam_nonneg]
    have : H - μ ≤ H * η := by nlinarith
    nlinarith


theorem branch_index_bounds {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : root_continuity_and_factorization Pl h_pl_type σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)) :
    j < m ∧ h < μ ∧ μ ≤ 1.9 * h ∧
      h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) ≤ 1.9 * h ∧
      h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) * Real.exp (-η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
  have h_t_pos : (0 : ℝ) < t := by exact_mod_cast hH.good_regime_t_positive
  have hh : 0 < h := lt_of_lt_of_le h_t_pos hH.neighborhood_ordering_transitivity
  have hη := hH.h_eta_pos_4
  obtain ⟨hb1, hb2⟩ := exp_grid_bracket hh hη hμ
  rw [← hκ] at hb1 hb2
  have h_poly_coeff_nonneg : A ≠ 0 := by
    intro h0
    have := hH.bound_A_jR_ge_R
    rw [h0] at this
    norm_num at this
  have kernel_nonzero_2 : step_indicator_matrix A f (e.up π) j κ ≠ 0 := by
    simp only [step_indicator_matrix, scale_predicate, grid_function_type.exists_J_prime_halved, (hD.1 ▸ hD.2 : j < f (e.up π) κ), ↓reduceIte, mul_one]
    exact h_poly_coeff_nonneg
  obtain ⟨transition_matrix_existence, from_membership⟩ := (hH.ok (e.up π)).2.2.2 j κ kernel_nonzero_2
  have hjm : j < m := lt_of_lt_of_le (hD.1 ▸ hD.2) (hH.f_eval_valuation_le_one _ _)
  have h_zero_ne_k : (0 : ℝ) ≤ κ := by exact_mod_cast le_trans hH.k0_nonneg_2 transition_matrix_existence
  have h_one_le_k : (κ : ℝ) + 1 ≤ k₁ := by exact_mod_cast from_membership
  have h_poly_ineq_6 : 1 ≤ Real.exp ((κ : ℝ) * η) := Real.one_le_exp (mul_nonneg h_zero_ne_k hη.le)
  have h_exp_bound_9 : Real.exp (((κ : ℝ) + 1) * η) ≤ 1.9 :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h_one_le_k hη.le)) hH.ratio
  have hsplit : Real.exp (((κ : ℝ) + 1) * η) * Real.exp (-η) = Real.exp ((κ : ℝ) * η) := by
    rw [← Real.exp_add]; ring_nf
  refine ⟨hjm, ?_, ?_, ?_, ?_, hb2⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · rw [mul_assoc, hsplit]; exact hb1

theorem upper_vertex_approximation_error {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : root_continuity_and_factorization Pl h_pl_type σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) (μ : ℝ) :
    |(((t⁻¹ • (t • approx_bound_fn h η (step_indicator_matrix A f) (e.up π) - Cone.cone_correction_term k (t • approx_bound_fn h η (step_indicator_matrix A f) (e.up π))
        (t • approx_bound_fn h η (step_indicator_matrix A f) (e.lo π)))) j μ : ℝ≥0) : ℝ) -
      (approx_bound_fn h η (construct_energy_bound e h η lam A f) (e.up π) j μ : ℝ)| ≤ η / 4 ∧
    ((t⁻¹ • (t • approx_bound_fn h η (step_indicator_matrix A f) (e.up π) - Cone.cone_correction_term k (t • approx_bound_fn h η (step_indicator_matrix A f) (e.up π))
        (t • approx_bound_fn h η (step_indicator_matrix A f) (e.lo π)))) j μ ≠ approx_bound_fn h η (construct_energy_bound e h η lam A f) (e.up π) j μ →
      j < m ∧ μ ∈ Set.Icc h (2 * h)) := by
  have h_t_pos : (0 : ℝ) < t := by exact_mod_cast hH.good_regime_t_positive
  have height_of_finite_family_nonneg : t ≠ 0 := ne_of_gt hH.good_regime_t_positive
  have h_extra_43 : 0 ≤ η / 4 := by linarith [hH.h_eta_pos_4]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Cone.cone_correction_term]
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [zero_case_nonpositive_mu _ hμ, h_extra_43]
  rw [upper_branch_decomposition e A f hμ π j]
  by_cases hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
  · obtain ⟨hjm, h_index_bounds, h_bound_121, h_height_le, h_branch_bound, h_29⟩ := branch_index_bounds hH π j hμ hD
    set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
    set H : ℝ := h * Real.exp (((κ : ℝ) + 1) * η) with h_height_def
    have h_poly_coeff_nonneg : A ≠ 0 := by
      intro h0
      have := hH.bound_A_jR_ge_R
      rw [h0] at this
      norm_num at this
    have hA2 : (1 / 2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hH.bound_A_jR_ge_R
    have hX : approx_bound_fn h η (step_indicator_matrix A f) (e.up π) j μ = A := by
      rw [of_eval_2 A f hμ, ← hκ]
      simp [(hD.1 ▸ hD.2 : j < f (e.up π) κ)]
    have hY : approx_bound_fn h η (step_indicator_matrix A f) (e.lo π) j μ = 0 := by
      rw [of_eval_2 A f hμ, ← hκ]
      simp [hD.1]
    rw [if_pos hD]
    simp only [hX, hY]
    have kernel_nonzero_2 : ¬ (t * A = t * 0) := by simp [height_of_finite_family_nonneg, h_poly_coeff_nonneg]
    rw [if_neg kernel_nonzero_2]
    have transition_matrix_existence : (0 : ℝ) < k := by have := hH.cur_k_pow_60_le_T; exact_mod_cast (by omega : 0 < k)
    have is_homogeneous := hH.log_sum_expansion
    have h_group_order_bound := hH.group_order_times_T_power_bound
    have hh : 0 < h := lt_of_lt_of_le h_t_pos hH.neighborhood_ordering_transitivity
    have h_approx_cond_14 : ((μ.toNNReal / (k : ℝ≥0) : ℝ≥0) : ℝ) = μ / k := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    have h_lift_endo_bound : μ.toNNReal / (k : ℝ≥0) ≤ t * A := by
      rw [← NNReal.coe_le_coe, h_approx_cond_14, NNReal.coe_mul, div_le_iff₀ transition_matrix_existence]
      nlinarith
    have h_z_eval : ((root_continuity_and_factorization.transform_state h η lam κ : ℝ≥0) : ℝ) = H / lam := by
      rw [root_continuity_and_factorization.transform_state, Real.coe_toNNReal]
      exact div_nonneg (by positivity) (by linarith)
    have interp_bound : root_continuity_and_factorization.transform_state h η lam κ ≤ A := by
      rw [← NNReal.coe_le_coe, h_z_eval, div_le_iff₀ (by linarith)]
      nlinarith
    have complex_sign_to_zmod2 : ((t⁻¹ * (t * A - μ.toNNReal / (k : ℝ≥0)) : ℝ≥0) : ℝ) - ((A - root_continuity_and_factorization.transform_state h η lam κ : ℝ≥0) : ℝ) =
        (H - μ) / lam := by
      rw [NNReal.coe_mul, NNReal.coe_sub h_lift_endo_bound, NNReal.coe_sub interp_bound, h_approx_cond_14, h_z_eval, NNReal.coe_inv, NNReal.coe_mul, is_homogeneous]
      field_simp
      ring
    obtain ⟨hg0, hg1⟩ := normalized_gap_bounds hh hH.h_eta_pos_4 h_branch_bound h_29 h_height_le h_group_order_bound
    refine ⟨?_, fun _ => ⟨hjm, by constructor <;> linarith⟩⟩
    rw [complex_sign_to_zmod2, abs_of_nonneg hg0]
    exact hg1
  · have heq : approx_bound_fn h η (step_indicator_matrix A f) (e.up π) j μ = approx_bound_fn h η (step_indicator_matrix A f) (e.lo π) j μ := by
      rw [of_eval_2 A f hμ, of_eval_2 A f hμ]
      congr 1
      have intertwining_structured_decomposition_partition_3 := hH.span_abbrev π (⌈Real.log (μ / h) / η⌉ - 1)
      by_cases h1 : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 intertwining_structured_decomposition_partition_3.1)]
      · rw [if_neg h1, if_neg]
        intro h2
        apply hD
        omega
    rw [if_neg hD]
    simp [heq, height_of_finite_family_nonneg, h_extra_43]

theorem lower_vertex_approximation_error {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : root_continuity_and_factorization Pl h_pl_type σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (π : Pl) (j : ℕ) (μ : ℝ) :
    |(((t⁻¹ • (t • approx_bound_fn h η (step_indicator_matrix A f) (e.lo π) + Cone.cone_correction_term k (t • approx_bound_fn h η (step_indicator_matrix A f) (e.up π))
        (t • approx_bound_fn h η (step_indicator_matrix A f) (e.lo π)))) j μ : ℝ≥0) : ℝ) -
      (approx_bound_fn h η (construct_energy_bound e h η lam A f) (e.lo π) j μ : ℝ)| ≤ η / 4 ∧
    ((t⁻¹ • (t • approx_bound_fn h η (step_indicator_matrix A f) (e.lo π) + Cone.cone_correction_term k (t • approx_bound_fn h η (step_indicator_matrix A f) (e.up π))
        (t • approx_bound_fn h η (step_indicator_matrix A f) (e.lo π)))) j μ ≠ approx_bound_fn h η (construct_energy_bound e h η lam A f) (e.lo π) j μ →
      j < m ∧ μ ∈ Set.Icc h (2 * h)) := by
  have h_t_pos : (0 : ℝ) < t := by exact_mod_cast hH.good_regime_t_positive
  have height_of_finite_family_nonneg : t ≠ 0 := ne_of_gt hH.good_regime_t_positive
  have h_extra_43 : 0 ≤ η / 4 := by linarith [hH.h_eta_pos_4]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Cone.cone_correction_term]
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [zero_case_nonpositive_mu _ hμ, h_extra_43]
  rw [lower_branch_decomposition e A f hμ π j]
  by_cases hD : j = f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) ∧
      f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) < f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1)
  · obtain ⟨hjm, h_index_bounds, h_bound_121, h_height_le, h_branch_bound, h_29⟩ := branch_index_bounds hH π j hμ hD
    set κ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hκ
    set H : ℝ := h * Real.exp (((κ : ℝ) + 1) * η) with h_height_def
    have h_poly_coeff_nonneg : A ≠ 0 := by
      intro h0
      have := hH.bound_A_jR_ge_R
      rw [h0] at this
      norm_num at this
    have hX : approx_bound_fn h η (step_indicator_matrix A f) (e.up π) j μ = A := by
      rw [of_eval_2 A f hμ, ← hκ]
      simp [(hD.1 ▸ hD.2 : j < f (e.up π) κ)]
    have hY : approx_bound_fn h η (step_indicator_matrix A f) (e.lo π) j μ = 0 := by
      rw [of_eval_2 A f hμ, ← hκ]
      simp [hD.1]
    rw [if_pos hD]
    simp only [hX, hY]
    have kernel_nonzero_2 : ¬ (t * A = t * 0) := by simp [height_of_finite_family_nonneg, h_poly_coeff_nonneg]
    rw [if_neg kernel_nonzero_2]
    have transition_matrix_existence : (0 : ℝ) < k := by have := hH.cur_k_pow_60_le_T; exact_mod_cast (by omega : 0 < k)
    have is_homogeneous := hH.log_sum_expansion
    have h_group_order_bound := hH.group_order_times_T_power_bound
    have hh : 0 < h := lt_of_lt_of_le h_t_pos hH.neighborhood_ordering_transitivity
    have h_approx_cond_14 : ((μ.toNNReal / (k : ℝ≥0) : ℝ≥0) : ℝ) = μ / k := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    have h_z_eval : ((root_continuity_and_factorization.transform_state h η lam κ : ℝ≥0) : ℝ) = H / lam := by
      rw [root_continuity_and_factorization.transform_state, Real.coe_toNNReal]
      exact div_nonneg (by positivity) (by linarith)
    have complex_sign_to_zmod2 : ((t⁻¹ * (t * 0 + μ.toNNReal / (k : ℝ≥0)) : ℝ≥0) : ℝ) - ((0 + root_continuity_and_factorization.transform_state h η lam κ : ℝ≥0) : ℝ) =
        -((H - μ) / lam) := by
      rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_add, h_approx_cond_14, h_z_eval, NNReal.coe_inv, NNReal.coe_mul, is_homogeneous]
      field_simp
      ring
    obtain ⟨hg0, hg1⟩ := normalized_gap_bounds hh hH.h_eta_pos_4 h_branch_bound h_29 h_height_le h_group_order_bound
    refine ⟨?_, fun _ => ⟨hjm, by constructor <;> linarith⟩⟩
    rw [complex_sign_to_zmod2, abs_neg, abs_of_nonneg hg0]
    exact hg1
  · have heq : approx_bound_fn h η (step_indicator_matrix A f) (e.up π) j μ = approx_bound_fn h η (step_indicator_matrix A f) (e.lo π) j μ := by
      rw [of_eval_2 A f hμ, of_eval_2 A f hμ]
      congr 1
      have intertwining_structured_decomposition_partition_3 := hH.span_abbrev π (⌈Real.log (μ / h) / η⌉ - 1)
      by_cases h1 : j < f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 intertwining_structured_decomposition_partition_3.1)]
      · rw [if_neg h1, if_neg]
        intro h2
        apply hD
        omega
    rw [if_neg hD]
    simp [heq, height_of_finite_family_nonneg, h_extra_43]

end spectral_character_approximation.cone_approximation_bounds_2
