module

public import Proofs.decomposition_strategy_data
public import Proofs.weight_scaling_preservation
public import Proofs.scaling_distance_bounds
public import Proofs.smoothness_distribution_transfer
public import Proofs.shifted_character_bound
public import Proofs.midpoint_closeness
public import Proofs.integral_operator_bounds
public import Proofs.bracket_norm_bounds
public import Proofs.pushforward_divergence_bound
public import Proofs.weighted_integral_cone
public import Proofs.normed_cone_structure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation.truncated_sequence_sieve_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space katet_metric_space

theorem indep_tower_vanishing {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ Δ : Type} {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') (hZ' : Loc Z')
    {y : w.A.M.F} (hy : y.step_mean = 0) (hfix : stabilizer_of_coloring Z y) : inner_product_form y (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z') = 0 := by
  have valuation_bound_submodule_2 : is_nonpositive_on_special_set (0 : w.A.M.F) := fun p _ => by simp
  have h' := (pythagorean_indep_families h (zero_norm_implies_special_property hy) valuation_bound_submodule_2 (by rw [op_zero_right]; exact zero_norm_implies_special_property hy) hfix (fixed_set_of_cocycle_nonempty_closed Z).1.zero
    (fixed_set_of_cocycle_nonempty_closed Z').1.zero (W_Z_satisfies_predicate (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hZ')).2.1
  rw [op_zero_right, midpoint_zero_left, inner_zero_right_normed_cone_structure_3, zero_cone_shift_subtraction_properties, add_zero] at h'
  exact h'

theorem smul_sequence_properties_and_bounds_2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem add_sequence_properties_and_bounds_2 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) : decreasing_truncated_sequence_prop n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, twisted_section, az⟩ := ha
  obtain ⟨measurable_bounded_implies_integrable_measurable_bounded_integrability, ⟨B, hB⟩, mul_e2_eq_self, fin2_to_int_embedding⟩ := hb
  refine ⟨fun m => (am m).add (measurable_bounded_implies_integrable_measurable_bounded_integrability m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (twisted_section m μ) (mul_e2_eq_self m μ), fun m hm => ?_⟩
  simp [az m hm, fin2_to_int_embedding m hm]

theorem smul_sequence_properties_and_bounds_3 {to_onnf_abbrev : Parameters} {a : ℕ → ℝ → ℝ≥0} (h : to_onnf_abbrev.consistent_weighting a) (t : ℝ≥0) : to_onnf_abbrev.consistent_weighting (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.2 m μ hμ, mul_zero]

theorem add_sequence_properties_and_bounds_3 {to_onnf_abbrev : Parameters} {a b : ℕ → ℝ → ℝ≥0} (ha : to_onnf_abbrev.consistent_weighting a) (hb : to_onnf_abbrev.consistent_weighting b) :
    to_onnf_abbrev.consistent_weighting (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem midpoint_bound_truncated_sequence_sieve_bounds {a b : ℕ → ℝ → ℝ≥0} (h : ∀ j μ, a j μ ≤ b j μ) (j : ℕ) (μ : ℝ) :
    ((1 / 2 : ℝ≥0) • (a + b)) j μ ≤ b j μ := by
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have h1 := h j μ
  have e : (1 / 2 : ℝ≥0) * (b j μ + b j μ) = b j μ := by rw [← two_mul, ← mul_assoc]; norm_num
  calc (1 / 2 : ℝ≥0) * (a j μ + b j μ) ≤ (1 / 2 : ℝ≥0) * (b j μ + b j μ) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) bot_le
    _ = b j μ := e

theorem log_bounds_from_exp_interval {T x : ℝ} (hT : 1 ≤ T)
    (beta_T_bounds : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ))
    (hlo : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ x) (hhi : x ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) :
    T ^ (1 / 2000 : ℝ) ≤ Real.log x ∧ Real.log x ≤ T ^ (1 / 1000 : ℝ) := by
  have hE : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have valuation_subring_integral : 0 < T := by linarith
  constructor
  · calc T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log hE hlo
  · calc Real.log x ≤ Real.log (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) := Real.log_le_log (hE.trans_le hlo) hhi
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hE.ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; ring
      _ ≤ _ := beta_T_bounds

theorem existence_intermediate_primes {T : ℝ} (hT : 4 ≤ T)
    (beta_T_bounds : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (h_q_exists_3 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q Q₂ : ℕ, 0 < Q ∧ 0 < Q₂ ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ)) ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ)) := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have fourier_parity : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (by positivity)
  have t_plus_s1_ne : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ analytic_approx
  have h_e_le_t : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 := one_le_mul_of_one_le_of_one_le fourier_parity t_plus_s1_ne
  have h_q_exists_6 : (q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := by
    have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast hq
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log zero_character_bounded_denominator).symm
      _ ≤ _ := Real.exp_le_exp.mpr h_q_exists_3
  have h2 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by
    have h4 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    calc Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 / 2 := by linarith
      _ ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T / 2 := by linarith
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by ring
  obtain ⟨Q, h_log_bound_24, hq_bound⟩ : ∃ Q : ℕ, (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 ∧
      Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 ≤ Q :=
    ⟨⌊Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2⌋₊, Nat.floor_le (by positivity), by
      have h1 := Nat.lt_floor_add_one (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2)
      linarith⟩
  obtain ⟨Q₂, q_two_exists, q2_exists⟩ : ∃ Q₂ : ℕ, (Q : ℝ) * T ^ 10 ≤ Q₂ ∧ (Q₂ : ℝ) < Q * T ^ 10 + 1 :=
    ⟨⌈(Q : ℝ) * T ^ 10⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hC : 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have h := mul_le_mul (mul_le_mul h_e_le_t t_plus_s1_ne zero_le_one (by positivity)) hT (by norm_num) (by positivity)
    calc (4 : ℝ) = 1 * 1 * 4 := by norm_num
      _ ≤ _ := h
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by
    calc (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 * T ^ 10 :=
          mul_le_mul_of_nonneg_right h_log_bound_24 (by positivity)
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by ring
  have h_adjoin_le_q : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ Q := (le_mul_of_one_le_right (by positivity) t_plus_s1_ne).trans hq_bound
  have h_transpose_mul_inv : (Q : ℝ) ≤ Q * T ^ 10 := le_mul_of_one_le_right (by positivity) t_plus_s1_ne
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) h_adjoin_le_q
  have hd_one_one : T ^ 11 ≤ T ^ 21 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have hEpos : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have log_q_upper_bound_2 : (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 :=
      mul_le_mul_of_nonneg_left hd_one_one hEpos.le
    have : 0 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 := by positivity
    linarith
  refine ⟨Q, Q₂, by exact_mod_cast h_log_height_nonneg_2, by exact_mod_cast (lt_of_lt_of_le h_log_height_nonneg_2 (h_transpose_mul_inv.trans q_two_exists)), ?_, q_two_exists,
    log_bounds_from_exp_interval analytic_approx beta_T_bounds h_adjoin_le_q log_q_upper_bound_2, log_bounds_from_exp_interval analytic_approx beta_T_bounds (h_adjoin_le_q.trans (h_transpose_mul_inv.trans q_two_exists)) (by linarith)⟩
  exact (mul_le_mul_of_nonneg_right h_q_exists_6 (by positivity)).trans hq_bound

theorem sieve_error_bound_truncated_sequence_sieve_bounds {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {N : ℝ} (valuation_bound_submodule_2 : 0 ≤ N) (hN : N ≤ 2 * sc.T ^ (1 / 1000 : ℝ)) :
    1 / sc.T + zmod_equidistribution_main.sieve_decay_power sc 2 ^ 2 / 50 + zmod_equidistribution_main.sieve_decay_power sc 2 + N * (4 * zmod_equidistribution_main.sieve_decay_power sc 2 + sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) ≤
      zmod_equidistribution_main.sieve_decay_power sc 3 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have e2_intertwining : zmod_equidistribution_main.sieve_decay_power sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold zmod_equidistribution_main.sieve_decay_power; norm_num
  have h_ratio_bound_6 : zmod_equidistribution_main.sieve_decay_power sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by unfold zmod_equidistribution_main.sieve_decay_power; norm_num
  set b := sc.T ^ (-(1 / 20 : ℝ)) with hb
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  have corollary_Q : 0 ≤ b := Real.rpow_nonneg valuation_subring_integral.le _
  have hs1 : 1 ≤ s := Real.one_le_rpow analytic_approx (by norm_num)
  have h_tail_sum_le_b : zmod_equidistribution_main.sieve_decay_power sc 2 ≤ b := by rw [e2_intertwining]; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_e2_nonneg : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := by rw [e2_intertwining]; exact Real.rpow_nonneg valuation_subring_integral.le _
  have h_tail_sum_le_one : zmod_equidistribution_main.sieve_decay_power sc 2 ≤ 1 := by rw [e2_intertwining]; exact Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
  have h_t_upper : 1 / sc.T ≤ b := by
    rw [hb, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hsq : zmod_equidistribution_main.sieve_decay_power sc 2 ^ 2 / 50 ≤ b := by nlinarith
  have quadratic_form_bound_by_rank : s * b = sc.T ^ (-(49 / 1000 : ℝ)) := by rw [hs, hb, ← Real.rpow_add valuation_subring_integral]; norm_num
  have h12 : (20 : ℝ) ≤ sc.T ^ (323 / 27000 : ℝ) := by
    have e1 : (10 : ℝ) ^ (50 : ℝ) = ((10 : ℝ) ^ (5000 : ℝ)) ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    have e2 : (10 : ℝ) ^ (5000 : ℝ) = (10 : ℝ) ^ (5000 : ℕ) := by exact_mod_cast Real.rpow_natCast (10 : ℝ) 5000
    have eval_rename_sum_inr_eq_aeval_map : (10 : ℝ) ^ (50 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by exact_mod_cast Real.rpow_natCast (10 : ℝ) 50
    have h1 : (10 : ℝ) ^ (50 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [e1, e2]; exact Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    have h2 : sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (323 / 27000 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have h3 : (20 : ℝ) ≤ (10 : ℝ) ^ (50 : ℝ) := by rw [eval_rename_sum_inr_eq_aeval_map]; norm_num
    linarith
  have hsplit : sc.T ^ (-(1 / 27 : ℝ)) = sc.T ^ (-(49 / 1000 : ℝ)) * sc.T ^ (323 / 27000 : ℝ) := by
    rw [← Real.rpow_add valuation_subring_integral]; norm_num
  have transition_matrix_existence : 0 ≤ sc.T ^ (-(49 / 1000 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  have hfin : 20 * (s * b) ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by
    rw [quadratic_form_bound_by_rank, h_ratio_bound_6, hsplit]; nlinarith
  have opaque_X_property_from_group_data : 4 * zmod_equidistribution_main.sieve_decay_power sc 2 + b + 1 / sc.T ≤ 6 * b := by linarith
  have h_sc_reaches : N * (4 * zmod_equidistribution_main.sieve_decay_power sc 2 + b + 1 / sc.T) ≤ 2 * s * (6 * b) :=
    mul_le_mul hN opaque_X_property_from_group_data (by positivity) (by positivity)
  have b_le_s_mul_b : b ≤ s * b := le_mul_of_one_le_left corollary_Q hs1
  nlinarith

end spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation.truncated_sequence_sieve_bounds

namespace spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {to_onnf_abbrev : Parameters} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem quadratic_form_lower_bound_distance_entropy_approximation (H : mirror_pair_structure w sc to_onnf_abbrev q q' p g g' top lam)
    {ζ₁ : structure_with_cell_distance_bound w sc q (p + (1 - lam) • g')} {ζ₂ : structure_with_cell_distance_bound w sc q' g} {ζ : structure_with_cell_distance_bound w sc q (p + (1 - lam) • g)}
    (hζ₁ : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ₁) (hζ₂ : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ₂) (hζ : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ)
    {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    norm_from_origin (ζ.Y Z) ^ 2 - zmod_equidistribution_main.sieve_decay_power sc 3 ≤ inner_product_form ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') (ζ.Y Z) := by
  classical
  have hT := H.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have ten_le_t_2 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have cumulative_implication : (4 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have pos_power_term : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, h_log_height_nonneg_2, h_q2_pos, h_mem_3, h_bound_q_two, ⟨hq_bound, h_log_bound_24⟩, ⟨q_two_exists, q2_exists⟩⟩ :=
    truncated_sequence_sieve_bounds.existence_intermediate_primes cumulative_implication H.beta_T_bounds pos_power_term H.nonzero_label
  haveI : NeZero Q := ⟨h_log_height_nonneg_2.ne'⟩
  haveI : NeZero Q₂ := ⟨h_q2_pos.ne'⟩
  obtain ⟨⟨h_height_fn, h_rank_bound_2⟩, ⟨special_elem, special_elements⟩, ⟨h_cell_distance_bound, hbound_2⟩, -, -⟩ := existence_of_special_elements_distance_entropy_approximation H
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := uniform_random_variable.fst_2 (E' := X') h_subset_4
  have hX' : uniform_random_variable X' := uniform_random_variable.snd (E := Z) h_subset_4
  have hI : Indep Z X' := uniform_random_variable.indep_2 h_subset_4
  have sp := H.iterative_join.1
  have sg := H.iterative_join.2.1
  have stop := H.iterative_join.2.2.2
  have constant_x_pow_p_minus_1 := H.tiles.1
  have tg := H.tiles.2.1
  have tiles_nested := H.tiles.2.2.2
  have group_property_g_holds := truncated_sequence_sieve_bounds.smul_sequence_properties_and_bounds_2 sg (1 - lam)
  have first_component_transcendental := truncated_sequence_sieve_bounds.smul_sequence_properties_and_bounds_3 tg (1 - lam)
  have property_B_monotone_in_R := truncated_sequence_sieve_bounds.add_sequence_properties_and_bounds_2 sp group_property_g_holds
  have ta := truncated_sequence_sieve_bounds.add_sequence_properties_and_bounds_3 constant_x_pow_p_minus_1 first_component_transcendental
  have hcg : ∀ j μ, ((1 - lam) • g) j μ ≤ (1 - lam) * g' j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (H.g_le_b j μ) bot_le
  have hat : ∀ j μ, (p + (1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    rw [Pi.add_apply]
    exact le_trans (add_le_add le_rfl (hcg j μ)) (H.le_top j μ)
  have hpa : ∀ j μ, p j μ ≤ (p + (1 - lam) • g) j μ := fun j μ => by rw [Pi.add_apply]; exact le_self_add
  have hca : ∀ j μ, ((1 - lam) • g) j μ ≤ (p + (1 - lam) • g) j μ := fun j μ => by
    rw [Pi.add_apply]; exact le_add_self
  have existence_special_eigenvector : ∀ j μ, p j μ ≤ top j μ := fun j μ => (hpa j μ).trans (hat j μ)
  have hct : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => (hca j μ).trans (hat j μ)
  have main_result_composition_height_quotient_p_adic_specialization := truncated_sequence_sieve_bounds.smul_sequence_properties_and_bounds_2 (truncated_sequence_sieve_bounds.add_sequence_properties_and_bounds_2 sp property_B_monotone_in_R) (1 / 2)
  have membership_in_edge_valuation_dichotomy := truncated_sequence_sieve_bounds.smul_sequence_properties_and_bounds_3 (truncated_sequence_sieve_bounds.add_sequence_properties_and_bounds_3 constant_x_pow_p_minus_1 ta) (1 / 2)
  have hm1 : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (p + (1 - lam) • g))) j μ ≤ top j μ := fun j μ =>
    (truncated_sequence_sieve_bounds.midpoint_bound_truncated_sequence_sieve_bounds hpa j μ).trans (hat j μ)
  obtain ⟨is_isomorphism_data⟩ := (H.theorem_sieve_with_prime_q0 p sp constant_x_pow_p_minus_1 existence_special_eigenvector).1 Q hq_bound h_log_bound_24
  obtain ⟨h_height_bound_9⟩ := (H.theorem_sieve_with_prime_q0 p sp constant_x_pow_p_minus_1 existence_special_eigenvector).1 Q₂ q_two_exists q2_exists
  obtain ⟨torsion_character_quotient_representation⟩ := (H.theorem_sieve_with_prime_q0 _ property_B_monotone_in_R ta hat).1 Q hq_bound h_log_bound_24
  obtain ⟨valuation_order_structure⟩ := (H.theorem_sieve_with_prime_q0 top stop tiles_nested fun _ _ => le_rfl).1 Q hq_bound h_log_bound_24
  obtain ⟨strengthened_height⟩ := (H.theorem_sieve_with_prime_q0 _ main_result_composition_height_quotient_p_adic_specialization membership_in_edge_valuation_dichotomy hm1).1 Q hq_bound h_log_bound_24
  obtain ⟨matroid_closure, h_matroid_closure⟩ := (H.theorem_sieve_with_prime_q0 _ main_result_composition_height_quotient_p_adic_specialization membership_in_edge_valuation_dichotomy hm1).2.1
  have hsupp : ∀ b : ℕ → ℝ → ℝ≥0, (∀ j μ, b j μ ≤ top j μ) → ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < sc.lo :=
    fun b hb m μ h => valuation_order_structure.supp m μ fun h0 => h (le_antisymm ((hb m μ).trans h0.le) zero_le)
  have house_one_le_one_house_function_and_theta_polynomials : ∀ b : ℕ → ℝ → ℝ≥0, (∀ j μ, b j μ ≤ top j μ) → ∀ m μ, b m μ ≤ 1 :=
    fun b hb m μ => (hb m μ).trans (valuation_order_structure.le_one m μ)
  have bound_add_diophantine_approximation_bounds_7 : weighted_integral_sum_additive_combinatorics_sieve sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) =
      weighted_integral_sum_additive_combinatorics_sieve sc.n p (p + (1 - lam) • g) + weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g) (p + (1 - lam) • g) :=
    zmod_equidistribution_main.scalar_sum_integral_bounds.integral_operator_additive_first_arg sc.n p ((1 - lam) • g) (p + (1 - lam) • g)
      (zmod_equidistribution_main.scalar_sum_integral_bounds.integrability_of_product_over_mu sp.1 property_B_monotone_in_R.1 (house_one_le_one_house_function_and_theta_polynomials p existence_special_eigenvector) (house_one_le_one_house_function_and_theta_polynomials _ hat) (hsupp p existence_special_eigenvector))
      (zmod_equidistribution_main.scalar_sum_integral_bounds.integrability_of_product_over_mu group_property_g_holds.1 property_B_monotone_in_R.1 (house_one_le_one_house_function_and_theta_polynomials _ hct) (house_one_le_one_house_function_and_theta_polynomials _ hat) (hsupp _ hct))
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.gaussian_sum_one_dim_bound
    rw [h] at h1
    simp at h1
  have hw := sc.scaled_component_has P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
  have h_r_bound_le_qy : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
  have gram_det_result : weighted_integral_sum_additive_combinatorics_sieve sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (self_bound_by_log property_B_monotone_in_R.1 (house_one_le_one_house_function_and_theta_polynomials _ hat) h_r_bound_le_qy fun m μ h => by
      obtain ⟨h1, h2⟩ := hsupp _ hat m μ h
      exact ⟨h1, h2.trans_le (hw.1.trans hw.2)⟩).trans hT.2.1
  have hn := abs_le.mp (hζ.sq_norm_eq_integral_sq Z one_point_weighted_sum_probabilistic_independence_bounds)
  have valuation_bound_submodule_2 := norm_nonneg_normed_cone_structure_3 (ζ.Y Z)
  have hs1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow analytic_approx (by norm_num)
  have t_inv_span_singleton : 1 / sc.T ≤ 1 := (div_le_one valuation_subring_integral).2 analytic_approx
  have h_factorial_bound : norm_from_origin (ζ.Y Z) ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by nlinarith [hn.2, gram_det_result, t_inv_span_singleton, hs1, valuation_bound_submodule_2]
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) (by positivity)).trans H.qq
  have h_eq_q : (q' : ℝ) ≤ q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ analytic_approx)).trans hq
  have h_q_le_q_4 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ analytic_approx)).trans h_mem_3
  have h_q_prime_pos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hshift := zmod_equidistribution_main.distance_bound_shifted_characters (a := p) (θ := lam) H.meet_bound_under_inclusion H.node_weight_log_bound h_mem_3 h_log_bound_24 hT is_isomorphism_data h_bound_q_two q2_exists h_height_bound_9 h_rank_bound_2
    (β := X') hX'.1 hX'
    (by
      rw [hX'.H, ZMod.card]
      exact (Real.log_le_log h_q_prime_pos (h_eq_q.trans h_q_le_q_4)).trans h_log_bound_24)
    one_point_weighted_sum_probabilistic_independence_bounds hI (fun d : ZMod q' => -((d.val : ℕ) : ℤ)) (fun d => by
      have boolean_component_weight : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
      have habs : |((-((d.val : ℕ) : ℤ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by
        push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
      rw [habs]
      calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
            mul_le_mul_of_nonneg_right boolean_component_weight (by positivity)
        _ ≤ (q : ℝ) := hq)
  have h_approx_cond_14 : shift_label Z ((fun d : ZMod q' => -((d.val : ℕ) : ℤ)) ∘ X') = fun o => Z o - ((X' o).val : ZMod q) := by
    funext o; simp [shift_label, sub_eq_add_neg]
  rw [h_approx_cond_14] at hshift
  have h1 := zmod_equidistribution_main.closeness_estimate_midpoint h_mem_3 h_log_bound_24 hT is_isomorphism_data torsion_character_quotient_representation strengthened_height h_matroid_closure h_rank_bound_2 hζ one_point_weighted_sum_probabilistic_independence_bounds
  have hsum := distance_bound_three_times H hζ₁ hζ₂ h_rank_bound_2 special_elements hbound_2 h_subset_4
  have hF0 : inner_product_form (ζ.Y Z) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') = 0 :=
    truncated_sequence_sieve_bounds.indep_tower_vanishing hI hX'.1 (ζ.mean Z one_point_weighted_sum_probabilistic_independence_bounds) (ζ.fix Z one_point_weighted_sum_probabilistic_independence_bounds)
  have v_le_bound_expr : weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g) (p + (1 - lam) • g) - zmod_equidistribution_main.sieve_decay_power sc 2 ≤
      inner_product_form (special_elem.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_cell_distance_bound.Y X') (ζ.Y Z) :=
    entropy_lower_bound_distance_entropy_approximation H special_elements hbound_2 property_B_monotone_in_R ta hat hζ h_subset_4
  set l := ζ.Y Z with hl
  set F := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' with hF
  set divisibility_witness : product_finite_type → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with h_aeval_eq_y
  set e := h_height_fn.Y divisibility_witness ⊞₂ lam • F with he
  set e' := h_height_fn.Y Z ⊞₂ lam • F with coroot_commutes_with_other_e
  set f := special_elem.Y divisibility_witness ⊞₂ h_cell_distance_bound.Y X' with hf
  set rational_pauli_element := (ζ₁.Y divisibility_witness ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • F with hQp
  have L1 := (abs_le.mp ((entropy_decomposition_determinant.normed_smul_metric_space.cross_inner_product_approx l rational_pauli_element (e ⊞₂ f)).trans
    (mul_le_mul_of_nonneg_left hsum valuation_bound_submodule_2))).1
  have L2 := entropy_decomposition_determinant.normed_smul_metric_space.additive_pairing l e f
  have pade_approximation_main := (abs_le.mp ((entropy_decomposition_determinant.normed_smul_metric_space.cross_inner_product_approx l e e').trans (mul_le_mul_of_nonneg_left hshift valuation_bound_submodule_2))).1
  have analytic_coordinate_subalgebra := entropy_decomposition_determinant.normed_smul_metric_space.additive_pairing l (h_height_fn.Y Z) (lam • F)
  have gram_matrix_determinant : inner_product_form l (lam • F) = 0 := by rw [entropy_decomposition_determinant.normed_smul_metric_space.inner_smul_right_normed_cone_structure, hF0, mul_zero]
  have block_matrix_decomposition_2_2 : inner_product_form l f = inner_product_form f l := entropy_decomposition_determinant.normed_smul_metric_space.inner_symm_normed_cone_structure l f
  have field_extension_approximation : inner_product_form l (h_height_fn.Y Z) = inner_product_form (h_height_fn.Y Z) l := entropy_decomposition_determinant.normed_smul_metric_space.inner_symm_normed_cone_structure _ _
  have galois_gl_finite_fiber := (abs_le.mp h1).1
  have hnum := truncated_sequence_sieve_bounds.sieve_error_bound_truncated_sequence_sieve_bounds hT valuation_bound_submodule_2 h_factorial_bound
  have hpos : 0 ≤ norm_from_origin l * (sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) := by positivity
  have exp_nilpotent_intertiner : norm_from_origin l * (4 * zmod_equidistribution_main.sieve_decay_power sc 2 + sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) =
      norm_from_origin l * (3 * zmod_equidistribution_main.sieve_decay_power sc 2) + norm_from_origin l * zmod_equidistribution_main.sieve_decay_power sc 2 + norm_from_origin l * (sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) := by ring
  rw [entropy_decomposition_determinant.normed_smul_metric_space.inner_symm_normed_cone_structure]
  have h_le_zmod_shift : -(norm_from_origin l * (3 * zmod_equidistribution_main.sieve_decay_power sc 2)) ≤ inner_product_form l rational_pauli_element - inner_product_form l (e ⊞₂ f) := L1
  have h_le_map_index : inner_product_form l e + inner_product_form l f ≤ inner_product_form l (e ⊞₂ f) := L2
  have A1 : inner_product_form l e + inner_product_form l f - norm_from_origin l * (3 * zmod_equidistribution_main.sieve_decay_power sc 2) ≤ inner_product_form l rational_pauli_element := by linarith [h_le_zmod_shift, h_le_map_index]
  have A2 : inner_product_form l (h_height_fn.Y Z) - norm_from_origin l * zmod_equidistribution_main.sieve_decay_power sc 2 ≤ inner_product_form l e := by linarith [pade_approximation_main, analytic_coordinate_subalgebra, gram_matrix_determinant]
  have coeff_map_ideal_image : weighted_integral_sum_additive_combinatorics_sieve sc.n p (p + (1 - lam) • g) - zmod_equidistribution_main.sieve_decay_power sc 2 ^ 2 / 100 ≤ inner_product_form l (h_height_fn.Y Z) := by linarith [field_extension_approximation, galois_gl_finite_fiber]
  have homogeneous_ideal_membership : weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g) (p + (1 - lam) • g) - zmod_equidistribution_main.sieve_decay_power sc 2 ≤ inner_product_form l f := by linarith [block_matrix_decomposition_2_2, v_le_bound_expr]
  have etale_subring_valuation : norm_from_origin l ^ 2 ≤ weighted_integral_sum_additive_combinatorics_sieve sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) + 1 / sc.T := by linarith [hn.1]
  have he0 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 2 ^ 2 := sq_nonneg _
  linarith [A1, A2, coeff_map_ideal_image, homogeneous_ideal_membership, etale_subring_valuation, bound_add_diophantine_approximation_bounds_7, hnum, hpos, exp_nilpotent_intertiner]

end spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation
