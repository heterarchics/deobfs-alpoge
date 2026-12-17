module
public import Proofs.diophantine_approximation_majorant
public import Proofs.piecewise_linear_bump
public import Proofs.nnreal_arithmetic_identity
public import Proofs.additive_combinatorics_sieve_20
public import Proofs.nnreal_smul_identity
public import Proofs.modular_approximation_independence
public import Proofs.fiberwise_independence_transfer
public import Proofs.convolution_threshold_lift
public import Proofs.additive_combinatorics_sieve_14

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

set_option maxHeartbeats 800000 in
theorem main_construction_data_additive_combinatorics_sieve.prime_weighted_construction (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) (S G L l η : ℝ) (q₁ : ℕ) [NeZero q₁]
    (U : ℝ → ℝ≥0),
    ultrafilter_growth_data ω S G → 2 ≤ L → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    L ^ c ≤ S → 100 * L ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G → Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector U) (fun _ => q₁) (l * L ^ c₀) (200 / S) →
    ∃ f : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (f P)) ∧ (∀ P μ, (f P μ : ℝ) ≤ 3) ∧
      (∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * piecewise_linear_kernel η (μ / l)).toNNReal) ∧
      w.compatibility_condition_extension_data_boundedness ω S 1 (fun P (_ : Unit) => zero_or_gamma_selector (f P)) (fun _ => q₁) (l * L ^ c) (700 / S) := by
  obtain ⟨c₂, hc₂⟩ := main_construction_data_additive_combinatorics_sieve.galois_transfer_bound c₀
  refine ⟨c₂ + 1, ?_⟩
  intro w ω S G L l η q₁ _ U hreg hL sl_condition hPL hLc h_finrank_le_s h_smooth_number_bound rat_smul_apply h_remaining_5 h_intro_108 hη h_exp_eta_le t_inv_sq_le hl hP p_s_power_bound h_chi_mul_2 extension_defect h_u_first h
  have h_height_bound_10 : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have h_last_bound_4 : (0 : ℝ) < l := by linarith
  have kernel_nonzero : ω.S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := ω.gaussian_sum_one_dim_bound
    rw [hemp, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀, max_image⟩ := ω.S.exists_max_image (fun P => (P : ℕ)) kernel_nonzero
  set dehydrate_polynomial : ℕ := ⌈4 * ((P₀ : ℕ) : ℝ) * S ^ 20⌉₊ with h_root_exists
  have four_p_s_pow_le_dehydrate : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ dehydrate_polynomial := by
    intro P hP'
    have h1 : ((P : ℕ) : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast max_image P hP'
    have h_pow_le_pow_30 : (0 : ℝ) ≤ S ^ 20 := by positivity
    have h2 : 4 * ((P : ℕ) : ℝ) * S ^ 20 ≤ 4 * ((P₀ : ℕ) : ℝ) * S ^ 20 := by
      apply mul_le_mul_of_nonneg_right _ h_pow_le_pow_30
      linarith
    exact h2.trans (Nat.le_ceil _)
  have h_dehydrate_pos : 0 < dehydrate_polynomial := by
    have := four_p_s_pow_le_dehydrate P₀ hP₀
    have h_card_bound_6 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (hP P₀ hP₀).1
    have : (0 : ℝ) < dehydrate_polynomial := lt_of_lt_of_le (by positivity) this
    exact_mod_cast this
  haveI : NeZero dehydrate_polynomial := ⟨h_dehydrate_pos.ne'⟩
  have h_poly_bound_3 : (dehydrate_polynomial : ℝ) * S ^ 40 ≤ q₁ := by
    have h1 : (dehydrate_polynomial : ℝ) ≤ 4 * ((P₀ : ℕ) : ℝ) * S ^ 20 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 := p_s_power_bound P₀ hP₀
    have hP1 : (1 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (by have := (hP P₀ hP₀).1; omega : 1 ≤ (P₀ : ℕ))
    have h_bound_78 : (1 : ℝ) ≤ S ^ 40 := one_le_pow₀ (by linarith)
    have h_pow_le_pow_30 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    calc (dehydrate_polynomial : ℝ) * S ^ 40 ≤ (4 * ((P₀ : ℕ) : ℝ) * S ^ 20 + 1) * S ^ 40 := by gcongr
      _ = 4 * (((P₀ : ℕ) : ℝ) * S ^ 60) + S ^ 40 := by ring
      _ ≤ 100 * ((P₀ : ℕ) : ℝ) * S ^ 60 := by
        have h_div_le_self : S ^ 40 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have reduction_coordinate_height_dichotomy : S ^ 60 ≤ ((P₀ : ℕ) : ℝ) * S ^ 60 := le_mul_of_one_le_left (by positivity) hP1
        nlinarith
      _ ≤ q₁ := h2
  obtain ⟨X, hX, -⟩ := integer_module_rank_bound (ZMod q₁) (Z := fun _ : saturation_set => ()) ⟨∅, fun _ _ _ => rfl⟩
  obtain ⟨Y, hY, hYX⟩ := integer_module_rank_bound (ZMod dehydrate_polynomial) hX.1
  have hXY : proper_analytic_action_data (pair_height_add X Y) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hY, hYX.symm⟩
  have h_mem_t : ∀ P ∈ ω.S, ∃ weight_fn_2 γ₂ : ℝ → ℝ≥0, Measurable weight_fn_2 ∧ Measurable γ₂ ∧ (∀ μ, (weight_fn_2 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), weight_fn_2 μ - probabilistic_independence_bounds.scaled_length η l = probabilistic_independence_bounds.min_gap_nnreal η l μ) ∧
      ∀ e₁ e₂ : saturation_set → ZMod (P : ℕ), proper_analytic_action_data (pair_height_add e₁ e₂) →
        one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) (fun i => ((degree_triple i : ℕ) : ℤ))
                                                                  (fun v => l.toNNReal • w.convolution_decomposition_under_partition P U fun ω => e₁ ω + ((degree_triple v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.digits_to_matrix_element P weight_fn_2 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.digits_to_matrix_element P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) :=
    fun P hP' => w.main_existence_theorem_additive_combinatorics_sieve_7 (hP P hP').1 (w.implies_cohomological_bound_hypotheses_3.1 P) hη h_exp_eta_le hl (hP P hP').2 h_chi_mul_2 extension_defect h_u_first
  choose! weight_fn_2 γ₂ hγ using h_mem_t
  classical
  set f : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => predicate_monotone_in_radius_v2 (P : ℕ) (weight_fn_2 P) μ / l.toNNReal) else 0
    with hf_def
  set g : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => predicate_monotone_in_radius_v2 (P : ℕ) (γ₂ P) μ / l.toNNReal) else 0
    with g_def
  have measurable_step_indicator : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → Measurable (predicate_monotone_in_radius_v2 (P : ℕ) γ) := by
    intro P γ h_card_sum_2
    unfold predicate_monotone_in_radius_v2
    rw [w.implies_cohomological_bound_hypotheses_3.1 P]
    exact h_card_sum_2.indicator measurableSet_Ioo
  have h_step_indicator_bound : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, (∀ μ, (γ μ : ℝ) ≤ 3 * l) → ∀ μ,
      ((predicate_monotone_in_radius_v2 (P : ℕ) γ μ / l.toNNReal : ℝ≥0) : ℝ) ≤ 3 := by
    intro P γ h_gamma_le_b μ
    have hc : (predicate_monotone_in_radius_v2 (P : ℕ) γ μ : ℝ) ≤ 3 * l := by
      unfold predicate_monotone_in_radius_v2
      by_cases h : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval (P : ℕ)
      · rw [Set.indicator_of_mem h]; exact h_gamma_le_b μ
      · rw [Set.indicator_of_notMem h]; simp; linarith
    rw [NNReal.coe_div, Real.coe_toNNReal _ h_last_bound_4.le, div_le_iff₀ h_last_bound_4]
    linarith
  have hfm : ∀ P, Measurable (f P) := by
    intro P
    by_cases hP' : P ∈ ω.S
    · simp only [hf_def, hP', if_true]
      exact ((measurable_step_indicator P _ (hγ P hP').1).div_const _)
    · simp only [hf_def, hP', if_false]
      exact measurable_const
  have hgm : ∀ P, Measurable (g P) := by
    intro P
    by_cases hP' : P ∈ ω.S
    · simp only [g_def, hP', if_true]
      exact ((measurable_step_indicator P _ (hγ P hP').2.1).div_const _)
    · simp only [g_def, hP', if_false]
      exact measurable_const
  have hfb : ∀ P μ, (f P μ : ℝ) ≤ 3 := by
    intro P μ
    by_cases hP' : P ∈ ω.S
    · simp only [hf_def, hP', if_true]
      exact h_step_indicator_bound P _ (hγ P hP').2.2.1 μ
    · simp only [hf_def, hP', if_false, Pi.zero_apply, NNReal.coe_zero]; norm_num
  have hgb : ∀ P μ, (g P μ : ℝ) ≤ 3 := by
    intro P μ
    by_cases hP' : P ∈ ω.S
    · simp only [g_def, hP', if_true]
      exact h_step_indicator_bound P _ (hγ P hP').2.2.2.1 μ
    · simp only [g_def, hP', if_false, Pi.zero_apply, NNReal.coe_zero]; norm_num
  have hf : ∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * piecewise_linear_kernel η (μ / l)).toNNReal := by
    intro P hP' μ
    simp only [hf_def, hP', if_true]
    exact arithmetic_identity_nnreal (w.implies_cohomological_bound_hypotheses_3.1 P) hη h_exp_eta_le hl (hP P hP').2 (hγ P hP').2.2.2.2.1 μ
  refine ⟨f, hfm, hfb, hf, ?_⟩
  have smear_eq_sum_elim : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → (∀ μ, (γ μ : ℝ) ≤ 3 * l) →
      measurable_bdd_above_on_Ico (P : ℕ) γ ∧ measurable_bdd_above_on_Ico (P : ℕ) (predicate_monotone_in_radius_v2 (P : ℕ) γ) := by
    intro P γ h_card_sum_2 h_gamma_le_b
    have hb : ∀ μ, γ μ ≤ (3 * l).toNNReal := fun μ => (Real.le_toNNReal_iff_coe_le (by linarith)).2 (h_gamma_le_b μ)
    have hcb : ∀ μ, predicate_monotone_in_radius_v2 (P : ℕ) γ μ ≤ (3 * l).toNNReal := by
      intro μ
      unfold predicate_monotone_in_radius_v2
      by_cases h : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval (P : ℕ)
      · rw [Set.indicator_of_mem h]; exact hb μ
      · rw [Set.indicator_of_notMem h]; exact zero_le
    exact ⟨⟨h_card_sum_2, ⟨(3 * l).toNNReal, by rintro _ ⟨μ, -, rfl⟩; exact hb μ⟩⟩,
      ⟨measurable_step_indicator P γ h_card_sum_2, ⟨(3 * l).toNNReal, by rintro _ ⟨μ, -, rfl⟩; exact hcb μ⟩⟩⟩
  have hln : ∀ P : Nat.Primes, ∀ (e₁ e₂ : saturation_set → ZMod (P : ℕ)) (c : ℕ), proper_analytic_action_data (pair_height_add e₁ e₂) →
      proper_analytic_action_data (fun ω => e₁ ω + (c : ZMod (P : ℕ)) * e₂ ω) := by
    intro P e₁ e₂ c he
    haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
    have h2 : (fun ω => e₁ ω + (c : ZMod (P : ℕ)) * e₂ ω) = entropy_decomposition_determinant.probabilistic_independence_bounds.height_inv_real_le_two e₁ e₂ (c : ℤ) := by
      funext ω
      simp [entropy_decomposition_determinant.probabilistic_independence_bounds.height_inv_real_le_two]
    rw [h2]
    exact symmetry_extension.uniformity_scaled_pair he _
  have hfg : ∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : saturation_set → ZMod (P : ℕ), proper_analytic_action_data (pair_height_add e₁ e₂) →
        one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) (fun i => ((degree_triple i : ℕ) : ℤ))
                                                                  (fun v => l.toNNReal • w.convolution_decomposition_under_partition P U fun ω => e₁ ω + ((degree_triple v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          l.toNNReal • (w.convolution_decomposition_under_partition P (f P) (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.convolution_decomposition_under_partition P (g P) (fun ω => e₁ ω + 2 * e₂ ω)) := by
    intro P hP'
    refine ⟨hfm P, hgm P, hfb P, hgb P, fun e₁ e₂ he => ?_⟩
    obtain ⟨alpha_pow_sq_eq_one, module_hom, h_cayley_continuity, h2b, -, h_separation_4⟩ := hγ P hP'
    obtain ⟨hecke_Hv_satisfies_condition, hecke_condition_witness⟩ := smear_eq_sum_elim P _ alpha_pow_sq_eq_one h_cayley_continuity
    obtain ⟨p2, h_witness_104⟩ := smear_eq_sum_elim P _ module_hom h2b
    have h_inv_pow6_lower : proper_analytic_action_data (fun ω => e₁ ω + 6 * e₂ ω) := by simpa using hln P e₁ e₂ 6 he
    have double_submodule_via_product : proper_analytic_action_data (fun ω => e₁ ω + 2 * e₂ ω) := by simpa using hln P e₁ e₂ 2 he
    simp only [hf_def, g_def, hP', if_true]
    rw [box_equivariant, w.nnreal_smul_scaling_identity (hP P hP').1 (w.implies_cohomological_bound_hypotheses_3.1 P) h_last_bound_4 hecke_Hv_satisfies_condition hecke_condition_witness h_inv_pow6_lower,
      w.nnreal_smul_scaling_identity (hP P hP').1 (w.implies_cohomological_bound_hypotheses_3.1 P) h_last_bound_4 p2 h_witness_104 double_submodule_via_product]
    exact h_separation_4 e₁ e₂ he
  have h_pow_le_s_6 : L ^ c₂ ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hLc
  have h_lift_preserves_pair := hc₂ w ω S G L l η q₁ dehydrate_polynomial U X Y f g hreg hL sl_condition hPL h_pow_le_s_6 h_finrank_le_s h_smooth_number_bound rat_smul_apply h_remaining_5 h_intro_108 hη h_exp_eta_le hl hP p_s_power_bound
    four_p_s_pow_le_dehydrate h_poly_bound_3 hXY h_chi_mul_2 extension_defect hfg h
  have h_algebra_map_mem_2 : L ≤ S := by
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have nonvanishing_log_representation : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans h_algebra_map_mem_2
  have h_param_constraints_6 : parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨h_intro_108, fun P hP' => ?_⟩
    have := p_s_power_bound P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have h_pow_le_pow_30 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  obtain ⟨hX', hY', indep_pair⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hXY
  have one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω) := by
    have h1 := (Indep.apply_equiv_x hX' indep_pair fun y : ZMod dehydrate_polynomial => Equiv.addRight (((6 * ((y.val : ℕ) : ℤ) : ℤ)) : ZMod q₁)).1
    have e1 : (fun ω => (Equiv.addRight (((6 * (((Y ω).val : ℕ) : ℤ) : ℤ)) : ZMod q₁)) (X ω)) =
        coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω := by
      funext ω
      simp [coprimality_of_Z_up, inv_apply_2]
    rw [e1] at h1
    exact h1
  have hV₂ : Loc (inv_apply_2 (coprimality_of_Z_up X fun ω => 2 * inv_apply_2 Y ω)) :=
    hXY.1.pair_relation_base fun ω ω' e => by
      simp only [pair_height_add, Prod.mk.injEq] at e
      simp [coprimality_of_Z_up, inv_apply_2, e.1, e.2]
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have house_one_le_one_house_function_and_theta_polynomials : ∀ h : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (h P)) → (∀ P μ, (h P μ : ℝ) ≤ 3) →
      bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 (fun P (_ : Unit) => zero_or_gamma_selector (h P)) := by
    intro h hm hb
    refine ⟨fun P _ => ⟨fun _ => bounded_measurable_integrable_additive_combinatorics_sieve (hm P) ⟨3, fun μ => ?_⟩, fun _ m μ => ?_⟩, ?_,
      fun P hP' => by simpa using nonvanishing_log_representation P hP'⟩
    · have := hb P μ
      exact_mod_cast this
    · show ((zero_or_gamma_selector (h P) m μ : ℝ≥0) : ℝ) ≤ S
      by_cases hm0 : m = 0
      · simp only [zero_or_gamma_selector, hm0, if_true]
        linarith [hb P μ]
      · simp only [zero_or_gamma_selector, hm0, if_false, Pi.zero_apply, NNReal.coe_zero]
        linarith
    · simp only [Fintype.card_unit, Nat.cast_one]
      exact hS1
  have h_bounded_cond : bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 (fun P (_ : Unit) => zero_or_gamma_selector (f P)) := house_one_le_one_house_function_and_theta_polynomials f hfm hfb
  have h_bounded_log_bound : bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 (fun P (_ : Unit) => zero_or_gamma_selector (g P)) := house_one_le_one_house_function_and_theta_polynomials g hgm hgb
  have hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S 1
      (fun P => Sum.elim (fun (_ : Unit) => zero_or_gamma_selector (f P)) (fun (_ : Unit) => zero_or_gamma_selector (g P))) := by
    refine ⟨fun P hP' => ⟨fun α => ?_, fun α m μ => ?_⟩, ?_, fun P hP' => by simpa using nonvanishing_log_representation P hP'⟩
    · cases α with
      | inl a => exact (h_bounded_cond.1 P hP').1 a
      | inr a => exact (h_bounded_log_bound.1 P hP').1 a
    · cases α with
      | inl a => exact (h_bounded_cond.1 P hP').2 a m μ
      | inr a => exact (h_bounded_log_bound.1 P hP').2 a m μ
    · simp; linarith
  have hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → saturation_set → ZMod ((P : ℕ) ^ 1)),
      valid_modular_assignment (delta_i S) (Sum.elim E E')
        (Sum.elim (fun _ => inv_apply_2 (coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω)) (fun _ => inv_apply_2 (coprimality_of_Z_up X fun ω => 2 * inv_apply_2 Y ω))) ∧
        Indep (fun o α => E' α o) (pair_height_add (fun o (_ : Unit) => inv_apply_2 (coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω) o) (fun o α => E α o)) := by
    intro P hP'
    haveI : NeZero ((P : ℕ) ^ 1) := ⟨by simpa using P.2.ne_zero⟩
    have hm₁ : (P : ℕ) ^ 1 ≤ q₁ := by
      have h := p_s_power_bound P hP'
      have h_div_le_self : (1 : ℝ) ≤ S ^ 60 := one_le_pow₀ (by linarith)
      have : ((P : ℕ) : ℝ) ≤ q₁ := by nlinarith [Nat.cast_nonneg (α := ℝ) (P : ℕ)]
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ q₁)
    have map_witt_vector_eq : (P : ℕ) ^ 1 ≤ dehydrate_polynomial := by
      have h := four_p_s_pow_le_dehydrate P hP'
      have h_pow_le_pow_30 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
      have : ((P : ℕ) : ℝ) ≤ dehydrate_polynomial := by nlinarith [Nat.cast_nonneg (α := ℝ) (P : ℕ)]
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ dehydrate_polynomial)
    obtain ⟨E₆, E'', hu, hi, h_approx_8, he''⟩ := approximation_by_independent_modular_functions hXY ((P : ℕ) ^ 1) hm₁ map_witt_vector_eq
    obtain ⟨h_indep_24, hu'', -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
    have hcop : Nat.Coprime 4 ((P : ℕ) ^ 1) := by
      rw [pow_one]
      have h7 := (hP P hP').1
      have hnd : ¬ (P : ℕ) ∣ 4 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd)
    set u : (ZMod ((P : ℕ) ^ 1))ˣ := ZMod.unitOfCoprime 4 hcop with hu_def
    let e : ℤ × ZMod ((P : ℕ) ^ 1) → ZMod ((P : ℕ) ^ 1) ≃ ZMod ((P : ℕ) ^ 1) := fun w =>
      { toFun := fun b => w.2 - (u : ZMod ((P : ℕ) ^ 1)) * b
        invFun := fun c => ((u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) : ZMod ((P : ℕ) ^ 1)) * (w.2 - c)
        left_inv := fun b => by simp
        right_inv := fun c => by simp }
    have h_approx_cond_3 := Indep.apply_equiv_x hu'' hi e
    set E₂ : saturation_set → ZMod ((P : ℕ) ^ 1) := fun ω => E₆ ω - (u : ZMod ((P : ℕ) ^ 1)) * E'' ω with h_prob_indep_bound
    have h_shift_bound_6 : proper_analytic_action_data E₂ := h_approx_cond_3.1
    have h_shift_2 : Indep E₂ (pair_height_add (inv_apply_2 (coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω)) E₆) := h_approx_cond_3.2
    have hi₂ : Indep E₆ E₂ := (h_shift_2.mono (Z_independent_of_itself _) (Z_satisfies_property_with_shift _ _)).symm
    have hp : proper_analytic_action_data (pair_height_add E₆ E₂) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_indep_24, h_shift_bound_6, hi₂⟩
    let pm_identity : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
      { toFun := fun p => Sum.elim (fun _ => p.1) (fun _ => p.2)
        invFun := fun f => (f (Sum.inl ()), f (Sum.inr ()))
        left_inv := fun p => rfl
        right_inv := fun f => by funext x; cases x <;> rfl }
    have threshold_bound_indexing_construction : proper_analytic_action_data (fun o (α : Unit ⊕ Unit) => Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) => E₂) α o) := by
      have := equiv_preserves_valid_config hp pm_identity
      convert this using 2 with o
      funext α
      cases α <;> rfl
    have h_q1_ne_zero : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    have h_poly_pos_2 : (0 : ℝ) < dehydrate_polynomial := by exact_mod_cast h_dehydrate_pos
    have s_pow_20_pos : (0 : ℝ) < S ^ 20 := by positivity
    have ht : delta_i S = (S ^ 20)⁻¹ := by unfold delta_i; rw [inv_pow]
    have p_eq_maximal_ideal : (((P : ℕ) ^ 1 : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by simp
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (by have := (hP P hP').1; omega : 1 ≤ (P : ℕ))
    have b₁ : (((P : ℕ) ^ 1 : ℕ) : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 100 := by
      rw [p_eq_maximal_ideal, div_le_iff₀ h_q1_ne_zero]
      have h := p_s_power_bound P hP'
      have h_bound_78 : (1 : ℝ) ≤ S ^ 40 := one_le_pow₀ (by linarith)
      have antitone_bound : (S ^ 20)⁻¹ / 100 * (100 * ((P : ℕ) : ℝ) * S ^ 60) = ((P : ℕ) : ℝ) * S ^ 40 := by
        field_simp
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 100)
      have h_weighted_homog_sum : ((P : ℕ) : ℝ) ≤ ((P : ℕ) : ℝ) * S ^ 40 := le_mul_of_one_le_right (by linarith) h_bound_78
      linarith
    have b₂ : (((P : ℕ) ^ 1 : ℕ) : ℝ) / dehydrate_polynomial ≤ (S ^ 20)⁻¹ / 4 := by
      rw [p_eq_maximal_ideal, div_le_iff₀ h_poly_pos_2]
      have h := four_p_s_pow_le_dehydrate P hP'
      have e2_of_zero : (S ^ 20)⁻¹ / 4 * (4 * ((P : ℕ) : ℝ) * S ^ 20) = ((P : ℕ) : ℝ) := by
        field_simp
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 4)
      linarith
    have b₃ : 12 * (dehydrate_polynomial : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 2 := by
      rw [div_le_iff₀ h_q1_ne_zero]
      have h_k_pos_2 : (S ^ 20)⁻¹ / 2 * ((dehydrate_polynomial : ℝ) * S ^ 40) = (dehydrate_polynomial : ℝ) * S ^ 20 / 2 := by
        field_simp
      have := mul_le_mul_of_nonneg_left h_poly_bound_3 (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 2)
      have h_sq_le_pow4 : (24 : ℝ) ≤ S ^ 20 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      nlinarith
    have h_prob_bound_12 : probability_x (fun o => E₆ o ≠ real_span_lie ((P : ℕ) ^ 1) (inv_apply_2 (coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω)) o) ≤ delta_i S := by
      rw [ht]
      have : (S ^ 20)⁻¹ / 100 ≤ (S ^ 20)⁻¹ := by
        have : (0 : ℝ) ≤ (S ^ 20)⁻¹ := by positivity
        linarith
      linarith
    have h_prob_bound_2 : probability_x (fun o => E₂ o ≠ real_span_lie ((P : ℕ) ^ 1) (inv_apply_2 (coprimality_of_Z_up X fun ω => 2 * inv_apply_2 Y ω)) o) ≤ delta_i S := by
      have linear_le_tower := disagreement_rate_inequality (E₆ := E₆) (E' := E'') hXY 2 (by norm_num)
      have eta_in_interval : (u : ZMod ((P : ℕ) ^ 1)) = ((6 - 2 : ℕ) : ZMod ((P : ℕ) ^ 1)) := by
        rw [hu_def, ZMod.coe_unitOfCoprime]
      have h_prob_bound_7 : E₂ = fun ω => E₆ ω - ((6 - 2 : ℕ) : ZMod ((P : ℕ) ^ 1)) * E'' ω := by
        rw [h_prob_indep_bound, eta_in_interval]
      have shift_label_eq : (coprimality_of_Z_up X fun ω => 2 * inv_apply_2 Y ω) = coprimality_of_Z_up X fun ω => ((2 : ℕ) : ℤ) * inv_apply_2 Y ω := by
        simp
      rw [h_prob_bound_7, shift_label_eq]
      rw [ht]
      have h0 : (0 : ℝ) ≤ (S ^ 20)⁻¹ := by positivity
      linarith
    refine ⟨fun _ => E₆, fun _ => E₂, ⟨threshold_bound_indexing_construction, fun α => ?_⟩, ?_⟩
    · cases α with
      | inl _ => exact h_prob_bound_12
      | inr _ => exact h_prob_bound_2
    · refine h_shift_2.mono ?_ ?_
      · intro o o' h
        funext α
        exact h
      · intro o o' h
        simp only [pair_height_add, Prod.mk.injEq] at h ⊢
        exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩
  have has_deriv_g : (0 : ℝ) ≤ G := by
    have : (0 : ℝ) ≤ l ^ 2 := by positivity
    linarith
  have h_one_le_pow_20 : (1 : ℝ) ≤ L ^ c₂ := one_le_pow₀ (by linarith)
  have hB : l * L ^ c₂ ≤ G := by
    have h1 : l * L ^ c₂ ≤ l * S := mul_le_mul_of_nonneg_left h_pow_le_s_6 h_last_bound_4.le
    have h2 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_smooth_number_bound
    have h3 : l * S ≤ l * l := mul_le_mul_of_nonneg_left h2 h_last_bound_4.le
    nlinarith
  have he : 650 / S ≤ 1 := by
    rw [div_le_one hS0]
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have h_annulus_bound := main_construction_data_additive_combinatorics_sieve.fiberwise_independence_transfer hreg h_param_constraints_6 one_point_weighted_sum_probabilistic_independence_bounds hV₂ h_bounded_cond hst hind hB he h_lift_preserves_pair
  refine h_annulus_bound.mono' ?_ ?_
  · have h_self_pow : S ^ 30 ≤ l := by
      have : S ^ 30 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have h1 : S ^ 30 ≤ l * L ^ c₂ := le_trans h_self_pow (le_mul_of_one_le_right h_last_bound_4.le h_one_le_pow_20)
    have h2 : l * L ^ c₂ * 2 ≤ l * L ^ c₂ * L := mul_le_mul_of_nonneg_left hL (by positivity)
    have h3 : l * L ^ (c₂ + 1) = l * L ^ c₂ * L := by ring
    rw [h3]
    linarith
  · have e2 : (650 : ℝ) / S + 1 / S = 651 / S := by ring
    rw [e2]
    exact div_le_div_of_nonneg_right (by norm_num) hS0.le

end additive_combinatorics_sieve
