module

public import Proofs.zmod_tuple_bijections
public import Proofs.independence_norm_bounds
public import Proofs.weighted_integral_cone
public import Proofs.bilinear_integral_bound
public import Proofs.weighted_sum_step_decomposition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_coefficient_and_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.Filter

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem pairing_independent_of_partition {Γ : Type} [Fintype Γ] (u v : approximation_data_field_sieve_construction w Γ) (X X' : product_finite_type → Γ) (hX : uniform_random_variable X) (hX' : uniform_random_variable X') :
    inner_product_form (u.Y X) (v.Y X) = inner_product_form (u.Y X') (v.Y X') := by
  have h1 := norm_sq_expansion (u.Y X) (v.Y X)
  have h2 := norm_sq_expansion (u.Y X') (v.Y X')
  have e1 := matrix_word_data.y_image_constant u X X' hX hX'
  have e2 := matrix_word_data.y_image_constant v X X' hX hX'
  have eval_rename_sum_inr_eq_aeval_map : norm_from_origin (u.Y X ⊞₂ v.Y X) = norm_from_origin (u.Y X' ⊞₂ v.Y X') := matrix_word_data.y_image_constant (approximation_data_field_sieve_construction.cycle_add u v) X X' hX hX'
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map] at h1
  linarith

theorem window_function_characterization {g : Parameters} {κ m : ℕ} (i₀ kl uniform_zero_bound : ℕ) (α : is_norm_on_R2 κ m) (j i' : ℕ) {μ : ℝ} (hμ : μ ∈ g.pairing_map i') :
    weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α j μ = if i' ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound) ∧
      ((i₀ ≤ i' ∧ (α.2 : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m)) then 1 else 0 := by
  unfold weighted_sum_sieve_constructions
  rw [Finset.sum_congr rfl (g := fun i => if i' = i then
      (if (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) then (1 : ℝ≥0) else 0) else 0)]
  · rw [Finset.sum_ite_eq]
    by_cases h1 : i' ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound) <;>
      by_cases h2 : (i₀ ≤ i' ∧ (α.2 : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) <;> simp [h1, h2]
  · intro i _
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · have hn : μ ∉ g.pairing_map i := fun h => Set.disjoint_left.1 (g.disjoint_intervals hi) hμ h
      simp [hi, Set.indicator_of_notMem hn]

theorem window_function_bounded_by_one {g : Parameters} {κ m : ℕ} (i₀ kl uniform_zero_bound : ℕ) (α : is_norm_on_R2 κ m) (j : ℕ) (μ : ℝ) :
    weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α j μ ≤ 1 := by
  by_cases hμ : ∃ i', μ ∈ g.pairing_map i'
  · obtain ⟨i', h⟩ := hμ
    rw [window_function_characterization i₀ kl uniform_zero_bound α j i' h]
    split_ifs <;> simp
  · push_neg at hμ
    have h0 : weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α j μ = 0 := by
      unfold weighted_sum_sieve_constructions
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs
      · exact Set.indicator_of_notMem (hμ i) _
      · rfl
    rw [h0]
    exact zero_le_one

theorem filter_coefficient_vanishes_beyond_degree {g : Parameters} {κ m : ℕ} (i₀ kl uniform_zero_bound : ℕ) (α : is_norm_on_R2 κ m) {j : ℕ} (hj : m ≤ j) (μ : ℝ) :
    weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α j μ = 0 := by
  unfold weighted_sum_sieve_constructions
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg]
  omega

theorem filter_coefficient_measurable {g : Parameters} {κ m : ℕ} (i₀ kl uniform_zero_bound : ℕ) (α : is_norm_on_R2 κ m) (j : ℕ) :
    Measurable (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α j) := by
  unfold weighted_sum_sieve_constructions
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (MeasurableSet.const _) (measurable_const.indicator measurableSet_Ioc) measurable_const

def shifted_filter_def (g : Parameters) (i₀ kl uniform_zero_bound : ℕ) : Parameters where
  β := g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)
  η := g.η
  K := kl + uniform_zero_bound
  beta_pos_x := mul_pos g.beta_pos_x (Real.exp_pos _)
  h_eta_pos_4 := g.h_eta_pos_4
  eta_bound_7 := g.eta_bound_7

theorem shifted_filter_index_shift (g : Parameters) (i₀ kl uniform_zero_bound i : ℕ) :
    (shifted_filter_def g i₀ kl uniform_zero_bound).pairing_map i = g.pairing_map (i + (i₀ - kl)) := by
  unfold Parameters.pairing_map shifted_filter_def
  dsimp only
  congr 1
  · rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  · rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

theorem shifted_filter_supports_coefficient {g : Parameters} {κ m : ℕ} (i₀ kl uniform_zero_bound : ℕ) (exists_compatible_beta : kl ≤ i₀) (α : is_norm_on_R2 κ m) :
    (shifted_filter_def g i₀ kl uniform_zero_bound).consistent_weighting (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · rw [shifted_filter_index_shift] at hμ hμ'
    rw [window_function_characterization i₀ kl uniform_zero_bound α j _ hμ, window_function_characterization i₀ kl uniform_zero_bound α j _ hμ']
  · unfold weighted_sum_sieve_constructions
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · refine Set.indicator_of_notMem ?_ _
      have hi' := Finset.mem_Ico.1 hi
      have h := hμ (i - (i₀ - kl)) (by
        show i - (i₀ - kl) < kl + uniform_zero_bound
        omega)
      rwa [shifted_filter_index_shift, Nat.sub_add_cancel (by omega)] at h
    · rfl

theorem coefficient_sum_bound_filter_coefficient_and_approximation {g : Parameters} {κ m n : ℕ} {i₀ kl uniform_zero_bound : ℕ} {ε : ℝ} (α : is_norm_on_R2 κ m) (hmn : m ≤ n)
    (exists_compatible_beta : kl ≤ i₀) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1 / 10) (h_coeff_integrality : uniform_zero_bound = ⌈Real.log 2 / g.η⌉₊)
    (kl_lower_bound : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    weighted_integral_sum_additive_combinatorics_sieve n (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) ≤ m * ε⁻¹ := by
  have pred_trace : weighted_integral_sum_additive_combinatorics_sieve n (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) =
      weighted_integral_sum_additive_combinatorics_sieve m (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) := by
    unfold weighted_integral_sum_additive_combinatorics_sieve
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    simp [filter_coefficient_vanishes_beyond_degree i₀ kl uniform_zero_bound α hj']
  rw [pred_trace]
  refine (bilinear_form_bound_additive_combinatorics_sieve_3 (shifted_filter_supports_coefficient i₀ kl uniform_zero_bound exists_compatible_beta α) (window_function_bounded_by_one i₀ kl uniform_zero_bound α)
    (filter_coefficient_measurable i₀ kl uniform_zero_bound α)).trans ?_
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
  have hK : ((shifted_filter_def g i₀ kl uniform_zero_bound).K : ℝ) * (shifted_filter_def g i₀ kl uniform_zero_bound).η ≤ ε⁻¹ := by
    show ((kl + uniform_zero_bound : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact mul_le_mul_of_nonneg_left hK hm0

theorem approximation_error_bound_filter_coefficient_and_approximation {sc : sieve_parameter_context} {g : Parameters} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0} {i₀ kl uniform_zero_bound : ℕ}
    (hT : zmod_equidistribution_main.sieve_condition sc) (hS : lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound) {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α))
    (B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q) (hB : uniform_random_variable B) :
    norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B) ≤ Θ ^ 4 := by
  classical
  obtain ⟨h_t_lower_bound, -, h_ramification_tower⟩ := hT
  have aeval_homogeneous_scaling_span_integrality_transcendence := (zmod_equidistribution_main.independence_norm_misc.small sc.T sc.e h_t_lower_bound h_ramification_tower).1
  have hBc := (indep_pi_iff (E := fun α ω => B ω α)).1 hB
  have h_aux_6 : ∀ α, (J α).Y (fun o => B o α) ∈ zero_valued_set w.A (fun o => B o α) :=
    fun α => ⟨(J α).fix _ (hBc.1 α), (J α).mean _ (hBc.1 α)⟩
  have P : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B) ^ 2 =
      ∑ α, norm_from_origin ((J α).Y fun o => B o α) ^ 2 := by
    rw [← norm_sq_eq_sq_norm]
    simp only [← norm_sq_eq_sq_norm]
    exact zmod_equidistribution_main.independence_norm_misc.prod_sum_2 hBc.2 h_aux_6 h_aux_6
  have hΘ := hS.hundred_le_Theta
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.m_le_r) hS.r_le
  have hκ := hS.kappa_le_theta_3
  have hmn : m ≤ sc.n := hS.m_le_r.trans hS.r_le_n
  have reindex_valuation : ∀ α : is_norm_on_R2 κ m, norm_from_origin ((J α).Y fun o => B o α) ^ 2 ≤ Θ ^ 2 + 1 := by
    intro α
    have h1 := (abs_le.1 ((J α).squared_norm_approx_error_bound w (hBc.1 α))).2
    have h2 := coefficient_sum_bound_filter_coefficient_and_approximation (n := sc.n) α hmn hS.span_bound_via_scaled_vectors hS.ε_pos hS.epsilon_upper_bound_one_over_hundred hS.lattice_param_eq hS.perm_commutes_with_indexing
    have h3 : (m : ℝ) * ε⁻¹ ≤ Θ ^ 2 := by
      rw [sq]
      exact mul_le_mul hm hS.approx_weighted_bound (inv_nonneg.2 hS.ε_pos.le) (by linarith)
    linarith
  have hsum : ∑ α : is_norm_on_R2 κ m, norm_from_origin ((J α).Y fun o => B o α) ^ 2 ≤ (κ * (m + 1) : ℝ) * (Θ ^ 2 + 1) := by
    refine (Finset.sum_le_sum fun α _ => reindex_valuation α).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h_card_le_m : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) :=
    mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have h_det_norm_lower_bound : Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ (Θ ^ 4) ^ 2 := by
    have a1 : Θ + 1 ≤ 2 * Θ := by linarith
    have a2 : Θ ^ 2 + 1 ≤ 2 * Θ ^ 2 := by nlinarith
    have a3 : Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by
      have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
      gcongr
    have ackermann_bound_by_A : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
    have iterate_ack_four_le_ack_six : 4 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := mul_le_mul_of_nonneg_right (by norm_num at ackermann_bound_by_A; linarith) (by positivity)
    calc Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := a3
      _ = 4 * Θ ^ 4 := by ring
      _ ≤ Θ ^ 4 * Θ ^ 4 := iterate_ack_four_le_ack_six
      _ = (Θ ^ 4) ^ 2 := by ring
  have hsq : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B) ^ 2 ≤ (Θ ^ 4) ^ 2 := by
    rw [P]
    refine hsum.trans ((mul_le_mul_of_nonneg_right h_card_le_m (by positivity)).trans h_det_norm_lower_bound)
  have h0 := norm_nonneg_normed_cone_structure_3 ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B)
  have h4 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
  nlinarith

theorem dimension_growth_for_large_T (sc : sieve_parameter_context) (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 2 * zmod_equidistribution_main.sieve_decay_power sc 4 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h_q_pow_le_t : (2 : ℝ) ^ (122 : ℕ) ≤ sc.T :=
    le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 122)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 122 ≤ 5000))) hT
  have h2 : (2 : ℝ) ≤ sc.T ^ (2 / 243 : ℝ) := by
    have e : ((2 : ℝ) ^ (122 : ℕ)) ^ (2 / 243 : ℝ) = (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (2 : ℝ) ≤ (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show (1 : ℝ) ≤ 122 * (2 / 243) by norm_num)
      simpa using this
    calc (2 : ℝ) ≤ (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := h3
      _ = ((2 : ℝ) ^ (122 : ℕ)) ^ (2 / 243 : ℝ) := e.symm
      _ ≤ sc.T ^ (2 / 243 : ℝ) := Real.rpow_le_rpow (by positivity) h_q_pow_le_t (by norm_num)
  have hsplit : zmod_equidistribution_main.sieve_decay_power sc 5 = zmod_equidistribution_main.sieve_decay_power sc 4 * sc.T ^ (2 / 243 : ℝ) := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_add valuation_subring_integral]
    norm_num
  rw [hsplit]
  have h_component_weight_3 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    positivity
  nlinarith

end spectral_character_approximation.Filter.filter_coefficient_and_approximation
