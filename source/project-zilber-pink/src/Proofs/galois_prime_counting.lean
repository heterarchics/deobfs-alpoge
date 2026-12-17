module
public import Proofs.galois_field_major_prop
public import Proofs.reduction_mod_prime_power
public import Proofs.projection_module_properties
public import Proofs.valuation_represents_properties
public import Proofs.independence_error_transfer
public import Proofs.galois_approximation_bounds_4
public import Proofs.measure_lattice_good_pair
public import Proofs.piecewise_linear_bump
public import Proofs.nnreal_arithmetic_identity
public import Proofs.additive_combinatorics_sieve_20
public import Proofs.nnreal_smul_identity
public import Proofs.shear_matrix_equidistribution

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure additive_combinatorics_sieve.Field

set_option maxHeartbeats 800000 in
theorem main_construction_data_additive_combinatorics_sieve.prime_weighted_construction (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (S G AuxiliaryDataStructure l η : ℝ) (q₁ : ℕ) [NeZero q₁]
    (U : ℝ → ℝ≥0),
    w.ultrafilter_growth_data ω S G → w.supported_by_K_only ≤ AuxiliaryDataStructure → 2 ≤ AuxiliaryDataStructure → Real.log S ≤ AuxiliaryDataStructure → (∀ P ∈ ω.S, Real.log P ≤ AuxiliaryDataStructure) →
    AuxiliaryDataStructure ^ c ≤ S → 100 * AuxiliaryDataStructure ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ AuxiliaryDataStructure → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector U) β (fun _ => q₁) (l * AuxiliaryDataStructure ^ c₀) (200 / S) →
    ∃ f : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (f P)) ∧ (∀ P μ, (f P μ : ℝ) ≤ 3) ∧
      (∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * piecewise_linear_kernel η (μ / l)).toNNReal) ∧
      w.compatibility_condition_extension_data_boundedness ω S 1 (fun P (_ : Unit) => zero_or_gamma_selector (f P)) β (fun _ => q₁) (l * AuxiliaryDataStructure ^ c) (700 / S) := by
  obtain ⟨c₂, hc₂⟩ := main_construction_data_additive_combinatorics_sieve.galois_transfer_bound L c₀
  refine ⟨c₂ + 1, ?_⟩
  intro w ω β S G AuxiliaryDataStructure l η q₁ _ U hreg supported_by_k_3 hL sl_condition hPL hLc h_finrank_le_s h_smooth_number_bound rat_smul_apply h_remaining_5 h_intro_108 hη h_exp_eta_le t_inv_sq_le hl hP p_s_power_bound h_chi_mul_2 extension_defect h_u_first h
  have h_height_bound_10 : (100 : ℝ) ≤ S := hreg.1.1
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
  obtain ⟨X, Y, hXY, h_good_pair_2⟩ := exists_good_pair (D := w.D) q₁ dehydrate_polynomial
  have h_mem_t : ∀ P ∈ ω.S, ∃ weight_fn_2 γ₂ : ℝ → ℝ≥0, Measurable weight_fn_2 ∧ Measurable γ₂ ∧ (∀ μ, (weight_fn_2 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), weight_fn_2 μ - probabilistic_independence_bounds.scaled_length η l = probabilistic_independence_bounds.min_gap_nnreal η l μ) ∧
      ∀ e₁ e₂ : saturation_set → ZMod (P : ℕ), proper_analytic_action_data (pair_height_add e₁ e₂) →
        one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) (fun i => ((degree_triple i : ℕ) : ℤ))
                                                                  (fun v => l.toNNReal • w.omega_is_good.convolution_decomposition_under_partition P U fun ω => e₁ ω + ((degree_triple v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.omega_is_good.digits_to_matrix_element P weight_fn_2 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.omega_is_good.digits_to_matrix_element P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) :=
    fun P hP' => w.omega_is_good.main_existence_theorem_additive_combinatorics_sieve_7 (hP P hP').1 (w.omega_is_good.implies_cohomological_bound_hypotheses_3.1 P) hη h_exp_eta_le hl (hP P hP').2 h_chi_mul_2 extension_defect h_u_first
  choose! weight_fn_2 γ₂ hγ using h_mem_t
  classical
  set f : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => predicate_monotone_in_radius_v2 (P : ℕ) (weight_fn_2 P) μ / l.toNNReal) else 0
    with hf_def
  set g : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => predicate_monotone_in_radius_v2 (P : ℕ) (γ₂ P) μ / l.toNNReal) else 0
    with g_def
  have measurable_step_indicator : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → Measurable (predicate_monotone_in_radius_v2 (P : ℕ) γ) := by
    intro P γ h_card_sum_2
    unfold predicate_monotone_in_radius_v2
    rw [w.omega_is_good.implies_cohomological_bound_hypotheses_3.1 P]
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
    exact arithmetic_identity_nnreal (w.omega_is_good.implies_cohomological_bound_hypotheses_3.1 P) hη h_exp_eta_le hl (hP P hP').2 (hγ P hP').2.2.2.2.1 μ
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
                                                                  (fun v => l.toNNReal • w.omega_is_good.convolution_decomposition_under_partition P U fun ω => e₁ ω + ((degree_triple v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          l.toNNReal • (w.omega_is_good.convolution_decomposition_under_partition P (f P) (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.omega_is_good.convolution_decomposition_under_partition P (g P) (fun ω => e₁ ω + 2 * e₂ ω)) := by
    intro P hP'
    refine ⟨hfm P, hgm P, hfb P, hgb P, fun e₁ e₂ he => ?_⟩
    obtain ⟨alpha_pow_sq_eq_one, module_hom, h_cayley_continuity, h2b, -, h_separation_4⟩ := hγ P hP'
    obtain ⟨hecke_Hv_satisfies_condition, hecke_condition_witness⟩ := smear_eq_sum_elim P _ alpha_pow_sq_eq_one h_cayley_continuity
    obtain ⟨p2, h_witness_104⟩ := smear_eq_sum_elim P _ module_hom h2b
    have h_inv_pow6_lower : proper_analytic_action_data (fun ω => e₁ ω + 6 * e₂ ω) := by simpa using hln P e₁ e₂ 6 he
    have double_submodule_via_product : proper_analytic_action_data (fun ω => e₁ ω + 2 * e₂ ω) := by simpa using hln P e₁ e₂ 2 he
    simp only [hf_def, g_def, hP', if_true]
    rw [box_equivariant, w.omega_is_good.nnreal_smul_scaling_identity (hP P hP').1 (w.omega_is_good.implies_cohomological_bound_hypotheses_3.1 P) h_last_bound_4 hecke_Hv_satisfies_condition hecke_condition_witness h_inv_pow6_lower,
      w.omega_is_good.nnreal_smul_scaling_identity (hP P hP').1 (w.omega_is_good.implies_cohomological_bound_hypotheses_3.1 P) h_last_bound_4 p2 h_witness_104 double_submodule_via_product]
    exact h_separation_4 e₁ e₂ he
  have h_pow_le_s_6 : AuxiliaryDataStructure ^ c₂ ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hLc
  have h_lift_preserves_pair := hc₂ w ω β S G AuxiliaryDataStructure l η q₁ dehydrate_polynomial U X Y f g hreg supported_by_k_3 hL sl_condition hPL h_pow_le_s_6 h_finrank_le_s h_smooth_number_bound rat_smul_apply h_remaining_5 h_intro_108 hη h_exp_eta_le hl hP
    p_s_power_bound four_p_s_pow_le_dehydrate h_poly_bound_3 hXY h_chi_mul_2 extension_defect hfg h
  have h_algebra_map_mem_2 : AuxiliaryDataStructure ≤ S := by
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have nonvanishing_log_representation : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans h_algebra_map_mem_2
  have h_param_constraints_6 : w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨h_intro_108, fun P hP' => ?_⟩
    have := p_s_power_bound P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have h_pow_le_pow_30 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  have one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (w.elementary_row_map β X fun o => 6 * w.twisted_module_map β Y o) := scaling_preserves_good_pair (w.ext_galois_basis β) hXY 6
  have hV₂ : Loc (w.twisted_module_map β (w.elementary_row_map β X fun o => 2 * w.twisted_module_map β Y o)) := scaling_preserves_loc (w.ext_galois_basis β) h_good_pair_2 2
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
      w.valid_modular_assignment P 1 (delta_i S) (Sum.elim E E')
        (Sum.elim (fun _ => w.twisted_module_map β (w.elementary_row_map β X fun o => 6 * w.twisted_module_map β Y o))
          (fun _ => w.twisted_module_map β (w.elementary_row_map β X fun o => 2 * w.twisted_module_map β Y o))) ∧
        Indep (fun o α => E' α o)
          (pair_height_add (fun o (_ : Unit) => w.twisted_module_map β (w.elementary_row_map β X fun o => 6 * w.twisted_module_map β Y o) o) (fun o α => E α o)) := by
    intro P hP'
    have hSp : P ∈ w.multiplicative_submultiplicative := hreg.2.1 hP'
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
    set ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ 1) := w.ring_hom_map P hSp 1 with h_rho_def_2
    have hrd : ∀ a, w.gamma_existence_2 P 1 a = ρ a := fun a => w.reduction_congruence_equiv hSp 1 a
    have hρ : ∃ j, IsUnit (ρ (w.ext_galois_basis β j)) := by
      obtain ⟨j, hj⟩ := w.basis_unit_mod_prime_power hSp β 1
      exact ⟨j, by rw [← hrd]; exact hj⟩
    obtain ⟨E₆, E', hu, hi, h_approx_8, coroot_commutes_with_other_e⟩ := exists_modular_approximation_field_valuation_galois (w.ext_galois_basis β) hXY ρ hρ hm₁ map_witt_vector_eq
    have h_q1_ne_zero : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    have h_poly_pos_2 : (0 : ℝ) < dehydrate_polynomial := by exact_mod_cast h_dehydrate_pos
    have s_pow_20_pos : (0 : ℝ) < S ^ 20 := by positivity
    have ht : delta_i S = (S ^ 20)⁻¹ := by unfold delta_i; rw [inv_pow]
    have p_eq_maximal_ideal : (((P : ℕ) ^ 1 : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by simp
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
    have b₃ : 12 * (Fintype.card w.D : ℝ) * (dehydrate_polynomial : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 2 := by
      rw [div_le_iff₀ h_q1_ne_zero]
      have hd : (Fintype.card w.D : ℝ) ≤ S := hreg.nat_exp_growth_bound
      have h_k_pos_2 : (S ^ 20)⁻¹ / 2 * ((dehydrate_polynomial : ℝ) * S ^ 40) = (dehydrate_polynomial : ℝ) * S ^ 20 / 2 := by
        field_simp
      have u_pow_pos : (24 : ℝ) ≤ S ^ 19 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      have e2_of_zero : S ^ 20 = S * S ^ 19 := by ring
      have h_sq_le_pow4 : 24 * S ≤ S ^ 20 := by rw [e2_of_zero]; nlinarith
      have := mul_le_mul_of_nonneg_left h_poly_bound_3 (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 2)
      calc 12 * (Fintype.card w.D : ℝ) * (dehydrate_polynomial : ℝ) ≤ 12 * S * dehydrate_polynomial := by gcongr
        _ ≤ (dehydrate_polynomial : ℝ) * S ^ 20 / 2 := by nlinarith
        _ ≤ (S ^ 20)⁻¹ / 2 * q₁ := by rw [← h_k_pos_2]; exact this
    have hτ : probability_x (fun ω => E₆ ω ≠ ρ (inv_apply_2 (w.ext_galois_basis β) (add_basis_repr_to_zmod (w.ext_galois_basis β) (X ω) (6 * inv_apply_2 (w.ext_galois_basis β) (Y ω))))) +
        probability_x (fun ω => E' ω ≠ ρ (inv_apply_2 (w.ext_galois_basis β) (Y ω))) + 12 * Fintype.card w.D * (dehydrate_polynomial : ℝ) / q₁ ≤ delta_i S := by
      rw [ht]
      have h0 : (0 : ℝ) ≤ (S ^ 20)⁻¹ := by positivity
      linarith
    obtain ⟨hH, hI⟩ := prime_modulus_construction (w.ext_galois_basis β) hXY (hP P hP').1 ρ hu hi hτ
    have h2 : (((2 : ℕ) : ℤ) : 𝓞 L) = 2 := by norm_num
    simp only [h2] at hH
    refine ⟨fun _ => E₆, fun _ o => E₆ o - 4 * E' o, ?_, hI⟩
    unfold main_construction_data_additive_combinatorics_sieve.valid_modular_assignment
    refine ⟨hH.1, fun α => ?_⟩
    simp only [hrd]
    cases α with
    | inl a => exact hH.2 (Sum.inl a)
    | inr a => exact hH.2 (Sum.inr a)
  have has_deriv_g : (0 : ℝ) ≤ G := by
    have : (0 : ℝ) ≤ l ^ 2 := by positivity
    linarith
  have h_one_le_pow_20 : (1 : ℝ) ≤ AuxiliaryDataStructure ^ c₂ := one_le_pow₀ (by linarith)
  have hB : l * AuxiliaryDataStructure ^ c₂ ≤ G := by
    have h1 : l * AuxiliaryDataStructure ^ c₂ ≤ l * S := mul_le_mul_of_nonneg_left h_pow_le_s_6 h_last_bound_4.le
    have h2 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_smooth_number_bound
    have h3 : l * S ≤ l * l := mul_le_mul_of_nonneg_left h2 h_last_bound_4.le
    nlinarith
  have he : 650 / S ≤ 1 := by
    rw [div_le_one hS0]
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have h_annulus_bound := main_construction_data_additive_combinatorics_sieve.fiberwise_independence_transfer hreg h_param_constraints_6 one_point_weighted_sum_probabilistic_independence_bounds hV₂ h_bounded_cond hst hind hB he h_lift_preserves_pair
  refine h_annulus_bound.mono ?_ ?_
  · have h_self_pow : S ^ 30 ≤ l := by
      have : S ^ 30 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have h1 : S ^ 30 ≤ l * AuxiliaryDataStructure ^ c₂ := le_trans h_self_pow (le_mul_of_one_le_right h_last_bound_4.le h_one_le_pow_20)
    have h2 : l * AuxiliaryDataStructure ^ c₂ * 2 ≤ l * AuxiliaryDataStructure ^ c₂ * AuxiliaryDataStructure := mul_le_mul_of_nonneg_left hL (by positivity)
    have h3 : l * AuxiliaryDataStructure ^ (c₂ + 1) = l * AuxiliaryDataStructure ^ c₂ * AuxiliaryDataStructure := by ring
    rw [h3]
    linarith
  · have e2 : (650 : ℝ) / S + 1 / S = 651 / S := by ring
    rw [e2]
    exact div_le_div_of_nonneg_right (by norm_num) hS0.le

end additive_combinatorics_sieve.Field.field_galois_approximation
