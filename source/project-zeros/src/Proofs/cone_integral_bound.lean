module

public import Proofs.exponential_interval_sieve
public import Proofs.norm_locality_cone_indicator
public import Proofs.zmod_sieve_equidistribution
public import Proofs.independence_norm_bounds
public import Proofs.weighted_integral_cone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.cone_integral_and_weighted_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem integral_bound_by_K_eta_cone_integral_and_weighted_bounds {g : Parameters} {a : ℕ → ℝ → ℝ≥0}
    (hz : ∀ m μ, μ ∉ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) → a m μ = 0) (h1 : ∀ m μ, a m μ ≤ 1)
    (hm : ∀ m, Measurable (a m)) (m : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ g.K * g.η := by
  set B := g.β * Real.exp (g.K * g.η) with hB
  have hβ := g.beta_pos_x
  have h_card_le_iterate : g.β ≤ B := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.h_eta_pos_4; positivity))
  set f : ℝ → ℝ := fun μ => (a m μ : ℝ) * a m μ / μ
  set u : ℝ → ℝ := (Set.Ioc g.β B).indicator fun μ => μ⁻¹
  have hfu : ∀ μ ∈ Set.Ioi (0 : ℝ), f μ ≤ u μ := by
    intro μ hμ
    by_cases hI : μ ∈ Set.Ioc g.β B
    · simp only [f, u, Set.indicator_of_mem hI]
      have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
      have h_coeff_eq_5 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
      rw [div_eq_mul_inv]
      have : (a m μ : ℝ) * a m μ ≤ 1 := by nlinarith
      have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr (le_of_lt hμ)
      nlinarith
    · simp only [f, u, Set.indicator_of_notMem hI, hz m μ hI]
      simp
  have hf_meas : Measurable f := by
    have := hm m
    fun_prop
  have hu_int : IntegrableOn u (Set.Ioi 0) := by
    have : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β B) := by
      have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β B) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (this.integrable_indicator measurableSet_Ioc).integrableOn
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    refine Integrable.mono' hu_int hf_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
    have rational_in_zmultiples_implies_zero : 0 ≤ f μ := by
      simp only [f]
      have : (0 : ℝ) ≤ μ := le_of_lt hμ
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg rational_in_zmultiples_implies_zero]
    exact hfu μ hμ
  calc ∫ μ in Set.Ioi (0 : ℝ), f μ ≤ ∫ μ in Set.Ioi (0 : ℝ), u μ :=
        setIntegral_mono_on hf_int hu_int measurableSet_Ioi hfu
    _ = ∫ μ in Set.Ioc g.β B, μ⁻¹ := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        congr 1
        rw [Set.inter_eq_left.mpr]
        exact fun x hx => lt_trans hβ hx.1
    _ = Real.log (B / g.β) := by
        rw [← intervalIntegral.integral_of_le h_card_le_iterate, integral_inv_of_pos hβ (lt_of_lt_of_le hβ h_card_le_iterate)]
    _ = g.K * g.η := by
        rw [hB, mul_div_cancel_left₀ _ (ne_of_gt hβ), Real.log_exp]


def modify_params_beta_eta_K (g : Parameters) (i₀ kl uniform_zero_bound : ℕ) : Parameters where
  β := g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)
  η := g.η
  K := kl + uniform_zero_bound
  beta_pos_x := mul_pos g.beta_pos_x (Real.exp_pos _)
  h_eta_pos_4 := g.h_eta_pos_4
  eta_bound_7 := g.eta_bound_7

theorem modified_params_interval_equals_target_set {g : Parameters} {i₀ kl uniform_zero_bound : ℕ} (exists_compatible_beta : kl ≤ i₀) :
    Set.Ioc (modify_params_beta_eta_K g i₀ kl uniform_zero_bound).β ((modify_params_beta_eta_K g i₀ kl uniform_zero_bound).β *
      Real.exp ((modify_params_beta_eta_K g i₀ kl uniform_zero_bound).K * (modify_params_beta_eta_K g i₀ kl uniform_zero_bound).η)) = filter_union_over_range g i₀ kl uniform_zero_bound := by
  unfold filter_union_over_range modify_params_beta_eta_K
  dsimp only
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  push_cast [Nat.cast_sub exists_compatible_beta]
  ring

theorem cone_indicator_cardinality_bound {g : Parameters} {n i₀ kl uniform_zero_bound : ℕ} {ε : ℝ} (exists_compatible_beta : kl ≤ i₀) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1 / 10)
    (h_coeff_integrality : uniform_zero_bound = ⌈Real.log 2 / g.η⌉₊) (kl_lower_bound : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    weighted_integral_sum_additive_combinatorics_sieve n (Cone.truncate_at_j n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0))) (Cone.truncate_at_j n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0))) ≤ n * ε⁻¹ := by
  have hz : ∀ j μ, μ ∉ Set.Ioc (modify_params_beta_eta_K g i₀ kl uniform_zero_bound).β ((modify_params_beta_eta_K g i₀ kl uniform_zero_bound).β *
      Real.exp ((modify_params_beta_eta_K g i₀ kl uniform_zero_bound).K * (modify_params_beta_eta_K g i₀ kl uniform_zero_bound).η)) → Cone.truncate_at_j n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0)) j μ = 0 := by
    intro j μ hμ
    rw [modified_params_interval_equals_target_set exists_compatible_beta] at hμ
    simp only [Cone.truncate_at_j]
    split_ifs
    · exact Set.indicator_of_notMem hμ _
    · rfl
  have h1 : ∀ j μ, Cone.truncate_at_j n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0)) j μ ≤ 1 := by
    intro j μ
    simp only [Cone.truncate_at_j]
    split_ifs
    · by_cases h : μ ∈ filter_union_over_range g i₀ kl uniform_zero_bound <;> simp [Set.indicator, h]
    · exact zero_le_one
  have hm : ∀ j, Measurable (Cone.truncate_at_j n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0)) j) := by
    intro j
    simp only [Cone.truncate_at_j]
    split_ifs
    · exact measurable_const.indicator (by unfold filter_union_over_range; exact measurableSet_Ioc)
    · exact measurable_const
  have hK : ((modify_params_beta_eta_K g i₀ kl uniform_zero_bound).K : ℝ) * (modify_params_beta_eta_K g i₀ kl uniform_zero_bound).η ≤ ε⁻¹ := by
    have hη := g.h_eta_pos_4
    have eta_le_one := g.eta_bound_7
    have h_epsilon_eq_inv : (10 : ℝ) ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hε]
      linarith
    have h_last_bound_3 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by linarith)
    have l_ne_one : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have linear_le_tower : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h_log_two_nonneg_3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hc1 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
      rw [kl_lower_bound]
      exact Nat.ceil_lt_add_one (div_nonneg h_last_bound_3 hη.le)
    have norm_inv_two_complex_le_one : (uniform_zero_bound : ℝ) < Real.log 2 / g.η + 1 := by
      rw [h_coeff_integrality]
      exact Nat.ceil_lt_add_one (div_nonneg h_log_two_nonneg_3 hη.le)
    show ((kl + uniform_zero_bound : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  unfold weighted_integral_sum_additive_combinatorics_sieve
  calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (Cone.truncate_at_j n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0)) j μ : ℝ) * Cone.truncate_at_j n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0)) j μ / μ
      ≤ ∑ _j ∈ Finset.range n, ε⁻¹ :=
        Finset.sum_le_sum fun j _ => (integral_bound_by_K_eta_cone_integral_and_weighted_bounds hz h1 hm j).trans hK
    _ = n * ε⁻¹ := by simp

theorem single_cone_y_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc sc' : sieve_parameter_context} {g : Parameters} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl uniform_zero_bound : ℕ} (hS : lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound) (hT : zmod_equidistribution_main.sieve_condition sc')
    (hn : sc'.n = m) {q : ℕ} [NeZero q] (J : w.field_sieve_data sc' q (Cone.truncate_at_j sc'.n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0))))
    {Z : product_finite_type → ZMod q} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) : norm_from_origin (J.Y Z) ≤ 2 * Θ := by
  obtain ⟨h_t_lower_bound, -, h_ramification_tower⟩ := hT
  have aeval_homogeneous_scaling_span_integrality_transcendence := (zmod_equidistribution_main.independence_norm_misc.small sc'.T sc'.e h_t_lower_bound h_ramification_tower).1
  have h1 := (abs_le.1 (J.squared_norm_approx_error_bound w one_point_weighted_sum_probabilistic_independence_bounds)).2
  have h2 := cone_indicator_cardinality_bound (n := sc'.n) hS.span_bound_via_scaled_vectors hS.ε_pos hS.epsilon_upper_bound_one_over_hundred hS.lattice_param_eq hS.perm_commutes_with_indexing
  have hΘ := hS.hundred_le_Theta
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.m_le_r) hS.r_le
  have h3 : (sc'.n : ℝ) * ε⁻¹ ≤ Θ ^ 2 := by
    rw [hn, sq]
    exact mul_le_mul hm hS.approx_weighted_bound (inv_nonneg.2 hS.ε_pos.le) (by linarith)
  have h4 : norm_from_origin (J.Y Z) ^ 2 ≤ (2 * Θ) ^ 2 := by nlinarith
  have h0 := norm_nonneg_normed_cone_structure_3 (J.Y Z)
  nlinarith

theorem multi_cone_weighted_sum_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc sc' : sieve_parameter_context} {g : Parameters} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl uniform_zero_bound : ℕ} (hS : lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound) (hT : zmod_equidistribution_main.sieve_condition sc')
    (hn : sc'.n = m) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.field_sieve_data sc' (Q' i) (Cone.truncate_at_j sc'.n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0))))
    (j : is_norm_on_R2 κ m → Fin (m + 1)) (Z : product_finite_type → ∀ α : is_norm_on_R2 κ m, ZMod (Q' (j α))) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, uniform_random_variable fun o => Z o α) :
    norm_from_origin (span_of_finset_pairwise Finset.univ fun α : is_norm_on_R2 κ m => ((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α) ≤ Θ ^ 5 := by
  refine (spectral_character_approximation.norm_locality_cone_indicator.finset_sum_norm_triangle _ _).trans ?_
  have hΘ := hS.hundred_le_Theta
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.m_le_r) hS.r_le
  have hκ := hS.kappa_le_theta_3
  have reindex_valuation : ∀ α : is_norm_on_R2 κ m, norm_from_origin (((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α) ≤ Θ * (2 * Θ) := by
    intro α
    rw [norm_smul_nnreal]
    have hc : (((m : ℝ≥0) - (α.2 : ℕ) : ℝ≥0) : ℝ) ≤ Θ :=
      le_trans (by exact_mod_cast (tsub_le_self : (m : ℝ≥0) - (α.2 : ℕ) ≤ m)) hm
    exact mul_le_mul hc (single_cone_y_bound hS hT hn (K (j α)) (one_point_weighted_sum_probabilistic_independence_bounds α)) (norm_nonneg_normed_cone_structure_3 _) (by linarith)
  have h_card_le_m : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have h_det_norm_lower_bound : Θ * (Θ + 1) * (Θ * (2 * Θ)) ≤ Θ ^ 5 := by
    have choice_2_aI1_n1_le_k0_2T : Θ + 1 ≤ 2 * Θ := by linarith
    have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
    calc Θ * (Θ + 1) * (Θ * (2 * Θ)) ≤ Θ * (2 * Θ) * (Θ * (2 * Θ)) := by gcongr
      _ = 4 * Θ ^ 4 := by ring
      _ ≤ Θ * Θ ^ 4 := by gcongr; linarith
      _ = Θ ^ 5 := by ring
  calc ∑ α : is_norm_on_R2 κ m, norm_from_origin (((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α)
      ≤ ∑ _α : is_norm_on_R2 κ m, Θ * (2 * Θ) := Finset.sum_le_sum fun α _ => reindex_valuation α
    _ = (κ * (m + 1) : ℝ) * (Θ * (2 * Θ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
    _ ≤ Θ * (Θ + 1) * (Θ * (2 * Θ)) := mul_le_mul_of_nonneg_right h_card_le_m (by positivity)
    _ ≤ Θ ^ 5 := h_det_norm_lower_bound

theorem cone_product_y_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc sc' : sieve_parameter_context} {g : Parameters} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl uniform_zero_bound : ℕ} (hS : lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound) (hT : zmod_equidistribution_main.sieve_condition sc')
    (hn : sc'.n = m) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.field_sieve_data sc' (Q' i) (Cone.truncate_at_j sc'.n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0))))
    (v : option_int_type) (X : product_finite_type → ultrametric_germ_davenport (κ := κ) Q') (hX : uniform_random_variable X) :
    norm_from_origin ((filter_construction_from_bijective (κ := κ) K v).Y X) ≤ Θ ^ 5 := by
  cases v with
  | some b =>
    exact multi_cone_weighted_sum_bound hS hT hn K (fun α => α.2) (fun o => zmod_polynomial_update b (X o))
      ((indep_pi_iff (E := fun α o => zmod_polynomial_update (κ := κ) b (X o) α)).1
        (matrix_word_data.composition_preserves_property_predicate_height_bounds (bijective_implies_surjective_on_fintype (zmod_polynomial_update_bijective b)) X hX)).1
  | none =>
    exact multi_cone_weighted_sum_bound hS hT hn K (fun α => Fin.rev α.2) (fun o => zmod_tuple_reverse_index (X o))
      ((indep_pi_iff (E := fun α o => zmod_tuple_reverse_index (X o) α)).1
        (matrix_word_data.composition_preserves_property_predicate_height_bounds (bijective_implies_surjective_on_fintype bijective_index_reversal) X hX)).1

end spectral_character_approximation.Filter.cone_integral_and_weighted_bounds
