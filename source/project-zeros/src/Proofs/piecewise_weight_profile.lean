module
public import Proofs.step_count_height_bounds
public import Proofs.tensor_solution_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.step_function_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate spectral_character_approximation.lattice_approximation_constructions

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem exp_grid_bracket (hh : 0 < h) (hη : 0 < η) {μ : ℝ} (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  have obtain_component : 0 < μ / h := div_pos hμ hh
  set x := Real.log (μ / h) / η with hx
  constructor
  · have h1 : (((⌈x⌉ - 1 : ℤ) : ℝ)) < x := by
      push_cast; linarith [Int.ceil_lt_add_one x]
    have h2 : (((⌈x⌉ - 1 : ℤ) : ℝ)) * η < Real.log (μ / h) := by
      rw [hx] at h1; exact (lt_div_iff₀ hη).mp h1
    have h3 : Real.exp ((((⌈x⌉ - 1 : ℤ) : ℝ)) * η) < μ / h :=
      calc Real.exp ((((⌈x⌉ - 1 : ℤ) : ℝ)) * η) < Real.exp (Real.log (μ / h)) :=
          Real.exp_lt_exp.mpr h2
        _ = μ / h := Real.exp_log obtain_component
    rw [lt_div_iff₀ hh, mul_comm] at h3
    exact h3
  · have h1 : x ≤ (((⌈x⌉ - 1 : ℤ) : ℝ)) + 1 := by push_cast; linarith [Int.le_ceil x]
    have h2 : Real.log (μ / h) ≤ ((((⌈x⌉ - 1 : ℤ) : ℝ)) + 1) * η := by
      rw [hx] at h1; exact (div_le_iff₀ hη).mp h1
    have h3 : μ / h ≤ Real.exp (((((⌈x⌉ - 1 : ℤ) : ℝ)) + 1) * η) :=
      calc μ / h = Real.exp (Real.log (μ / h)) := (Real.exp_log obtain_component).symm
        _ ≤ _ := Real.exp_le_exp.mpr h2
    rw [div_le_iff₀ hh, mul_comm] at h3
    exact h3

theorem no_bad_index (hN : large_params_struct h η β r k₀) {k : ℤ} {μ : ℝ}
    (hk : h * Real.exp (k * η) < μ)
    (hμ : μ ∉ large_mu_set (scaled_height h)) : ¬ exponential_in_beta_band h η β k := by
  rintro ⟨h1, -⟩
  simp only [large_mu_set, Set.mem_ofPred_eq, not_le] at hμ
  have hh := hN.h_pos
  have hβ := hN.beta_bound_4
  unfold scaled_height at h1 hμ
  norm_num at hμ
  nlinarith

theorem monotone_in_b_ratio_term_properties (hN : large_params_struct h η β r k₀) {l : ℕ} (hl : l ≤ ceiling_step_count β r) {μ b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) :
    calculate_ratio_term h β r b₁ (r * b₁) l μ ≤ calculate_ratio_term h β r b₂ (r * b₂) l μ := by
  have ha : 0 < scaled_height h := by unfold scaled_height; linarith [hN.h_pos]
  have hρ : (0 : ℝ) < total_step_count β r := by
    have := hN.h_r_ge_one_2; unfold total_step_count; positivity
  unfold calculate_ratio_term
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hab : scaled_height h * b₁ ≤ scaled_height h * b₂ := mul_le_mul_of_nonneg_left hb ha.le
  have hm1 : min (scaled_height h * b₁) μ ≤ min (scaled_height h * b₂) μ := min_le_min_right _ hab
  have exponential_inverse_for_level_two : min (scaled_height h * b₂) μ ≤ min (scaled_height h * b₁) μ + (scaled_height h * b₂ - scaled_height h * b₁) := by
    rcases le_total (scaled_height h * b₁) μ with h' | h'
    · rw [min_eq_left h']; linarith [min_le_left (scaled_height h * b₂) μ]
    · rw [min_eq_right h']; linarith [min_le_right (scaled_height h * b₂) μ]
  have hg : |max 0 (6 * min (scaled_height h * b₂) μ - 3 * scaled_height h * b₂ - 2 * μ) -
      max 0 (6 * min (scaled_height h * b₁) μ - 3 * scaled_height h * b₁ - 2 * μ)| ≤
        3 * (scaled_height h * b₂ - scaled_height h * b₁) := by
    rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
    refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
    rw [abs_le]; constructor <;> linarith
  have hl' : (l : ℝ) ≤ ceiling_step_count β r := by exact_mod_cast hl
  have hs : |(ceiling_step_count β r : ℝ) / 2 - l| ≤ ceiling_step_count β r / 2 := by
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hp : -(3 * (scaled_height h * b₂ - scaled_height h * b₁) * ((ceiling_step_count β r : ℝ) / 2)) ≤
      (max 0 (6 * min (scaled_height h * b₂) μ - 3 * scaled_height h * b₂ - 2 * μ) -
        max 0 (6 * min (scaled_height h * b₁) μ - 3 * scaled_height h * b₁ - 2 * μ)) *
        ((ceiling_step_count β r : ℝ) / 2 - l) := by
    refine le_trans ?_ (neg_abs_le _)
    rw [abs_mul, neg_le_neg_iff]
    exact mul_le_mul hg hs (abs_nonneg _) (by linarith)
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hδ : 0 ≤ 3 * scaled_height h * r * (b₂ - b₁) :=
    mul_nonneg (mul_nonneg (by linarith) hr) (by linarith)
  nlinarith

theorem calculate_ratio_term_upper_bound (hN : large_params_struct h η β r k₀) {l : ℕ} (hl : l ≤ ceiling_step_count β r) {μ b : ℝ} (hμ : 0 ≤ μ)
    (corollary_Q : 0 ≤ b) (hb1 : b ≤ 1) : calculate_ratio_term h β r b (r * b) l μ ≤ 1 := by
  have ha : 0 < scaled_height h := by unfold scaled_height; linarith [hN.h_pos]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have hρ : ((total_step_count β r : ℕ) : ℝ) = ceiling_step_count β r + 2 * r := by unfold total_step_count; push_cast; ring
  have hw : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have h_delta_bound_3 : (0 : ℝ) < total_step_count β r := by rw [hρ]; positivity
  unfold calculate_ratio_term
  rw [div_le_one (by positivity)]
  have hg0 : 0 ≤ max 0 (6 * min (scaled_height h * b) μ - 3 * scaled_height h * b - 2 * μ) := le_max_left _ _
  have hg : max 0 (6 * min (scaled_height h * b) μ - 3 * scaled_height h * b - 2 * μ) ≤ 3 * scaled_height h * b := by
    apply max_le (by positivity)
    linarith [min_le_left (scaled_height h * b) μ]
  have hl' : (l : ℝ) ≤ ceiling_step_count β r := by exact_mod_cast hl
  have hs : (ceiling_step_count β r : ℝ) / 2 - l ≤ ceiling_step_count β r / 2 := by
    linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hp : max 0 (6 * min (scaled_height h * b) μ - 3 * scaled_height h * b - 2 * μ) * ((ceiling_step_count β r : ℝ) / 2 - l) ≤
      3 * scaled_height h * b * ((ceiling_step_count β r : ℝ) / 2) := by
    calc _ ≤ max 0 (6 * min (scaled_height h * b) μ - 3 * scaled_height h * b - 2 * μ) * ((ceiling_step_count β r : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hs hg0
      _ ≤ _ := mul_le_mul_of_nonneg_right hg (by positivity)
  rw [hρ]
  have h1 : scaled_height h * b * ((r : ℝ) + ceiling_step_count β r) ≤ scaled_height h * ((r : ℝ) + ceiling_step_count β r) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  nlinarith

theorem kernel_bounded_by_one_step_function_properties_3 (i j : ℕ) (k : ℤ) : sieve_construction_estimates.op_a r η k₀ i j k ≤ 1 := by
  unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  all_goals simp

theorem antitone_in_j_bounded_index_compression_3 (i j : ℕ) (k : ℤ) :
    sieve_construction_estimates.op_a r η k₀ i (j + 1) k ≤ sieve_construction_estimates.op_a r η k₀ i j k := by
  unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
  split_ifs
  · apply Real.toNNReal_le_toNNReal
    have : ((i : ℝ) + j) / r ≤ ((i : ℝ) + (j + 1 : ℕ)) / r :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg _)
    linarith
  all_goals first | exact le_rfl | exact zero_le | (exfalso; omega)

theorem zero_for_large_j {i j : ℕ} (hr : 1 ≤ r) (hj : r ≤ j) (k : ℤ) :
    sieve_construction_estimates.op_a r η k₀ i j k = 0 := by
  unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
  split_ifs
  · rw [Real.toNNReal_eq_zero]
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have : (1 : ℝ) ≤ ((i : ℝ) + j) / r := by
      rw [le_div_iff₀ hr0]
      have : (r : ℝ) ≤ j := by exact_mod_cast hj
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    linarith
  all_goals first | rfl | (exfalso; omega)

theorem antitone_in_j_step_function_properties_3_3 (hN : large_params_struct h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ ceiling_step_count β r) (j : ℕ)
    (k : ℤ) : conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) l (j + 1) k ≤
      conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) l j k := by
  unfold conditional_transform
  split_ifs
  · unfold map_to_nnreal
    apply Real.toNNReal_le_toNNReal
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    exact monotone_in_b_ratio_term_properties hN hl (NNReal.coe_le_coe.mpr (antitone_in_j_bounded_index_compression_3 i j k))
  all_goals first | exact le_rfl | exact zero_le | (exfalso; omega)

theorem upper_bound_step_function_properties_3 (hN : large_params_struct h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ ceiling_step_count β r) (j : ℕ)
    (k : ℤ) :
    conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) l j k ≤
      1 + Real.toNNReal ((2 - 4 / 5 * β) * ceiling_step_count β r / (3 * total_step_count β r)) := by
  unfold conditional_transform
  split_ifs
  · unfold map_to_nnreal
    refine le_trans ?_ le_self_add
    rw [Real.toNNReal_le_one]
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    exact calculate_ratio_term_upper_bound hN hl (by unfold exponential_scale; exact (mul_pos hN.h_pos (Real.exp_pos _)).le)
      (NNReal.coe_nonneg _) (by exact_mod_cast kernel_bounded_by_one_step_function_properties_3 i j k)
  · exact le_add_self
  all_goals exact zero_le

theorem vanishes_for_large_j_step_function_properties_3_3 (hN : large_params_struct h η β r k₀) (i l : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) l j k = 0 := by
  unfold conditional_transform
  split_ifs
  · unfold map_to_nnreal
    simp only [zero_for_large_j hN.h_r_ge_one_2 hj, mul_zero, NNReal.coe_zero, Real.toNNReal_eq_zero]
    have hμ : 0 < exponential_scale h η k := mul_pos hN.h_pos (Real.exp_pos _)
    unfold calculate_ratio_term
    simp only [mul_zero, min_eq_left hμ.le]
    rw [max_eq_left (by linarith : 0 - 0 - 2 * exponential_scale h η k ≤ 0)]
    simp
  all_goals first | rfl | (exfalso; omega)

theorem P_measurable (P : grid_function_type) (j : ℕ) : Measurable (P.iterative_join h η j) := by
  unfold grid_function_type.iterative_join
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η).ceil

theorem step_function_bounded_step_function_properties_3 {P : grid_function_type} {B : ℝ≥0} (hP : ∀ j k, P j k ≤ B) (j : ℕ) (μ : ℝ) :
    P.iterative_join h η j μ ≤ B := by
  unfold grid_function_type.iterative_join
  split_ifs
  · exact hP _ _
  · exact zero_le

theorem P_antitone {P : grid_function_type} (hP : ∀ j k, P (j + 1) k ≤ P j k) (j : ℕ) (μ : ℝ) :
    P.iterative_join h η (j + 1) μ ≤ P.iterative_join h η j μ := by
  unfold grid_function_type.iterative_join
  split_ifs
  · exact hP _ _
  · exact le_rfl

theorem zero_if_all_zero {P : grid_function_type} {j : ℕ} (hP : ∀ k, P j k = 0) : P.iterative_join h η j = 0 := by
  funext μ
  unfold grid_function_type.iterative_join
  split_ifs
  · exact hP _
  · rfl

theorem property_step_function_properties_3 (hN : large_params_struct h η β r k₀) {n : ℕ} (hrn : r ≤ n) (i : ℕ) :
    cone_evaluation_bounds.all_satisfy_predicate (r := ceiling_step_count β r) n fun l j μ => (Real.toNNReal (3 * scaled_height h * total_step_count β r) * (conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) l).iterative_join h η j μ +
        (if j < r then (exponential_interval_set h η k₀).indicator (fun _ => Real.toNNReal (30 * scaled_height h * total_step_count β r * η)) μ else 0)) := by
  intro l
  have hl : (l : ℕ) ≤ ceiling_step_count β r := Nat.lt_succ_iff.mp l.is_lt
  have h_ball_bound_2 : MeasurableSet (exponential_interval_set h η k₀) :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  refine ⟨fun j => ?_, ⟨Real.toNNReal (3 * scaled_height h * total_step_count β r) *
      (1 + Real.toNNReal ((2 - 4 / 5 * β) * ceiling_step_count β r / (3 * total_step_count β r))) +
      Real.toNNReal (30 * scaled_height h * total_step_count β r * η), fun j μ => ?_⟩, fun j μ => ?_, fun m hm => ?_⟩
  · refine (measurable_const.mul (P_measurable _ j)).add ?_
    by_cases hj : j < r
    · simp only [hj, ↓reduceIte]
      exact measurable_const.indicator h_ball_bound_2
    · simp only [hj, ↓reduceIte]
      exact measurable_const
  · refine add_le_add (mul_le_mul_of_nonneg_left
      (step_function_bounded_step_function_properties_3 (fun j k => upper_bound_step_function_properties_3 hN i hl j k) j μ) zero_le) ?_
    split_ifs
    · exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le)
    · exact zero_le
  · refine add_le_add (mul_le_mul_of_nonneg_left
      (P_antitone (fun j k => antitone_in_j_step_function_properties_3_3 hN i hl j k) j μ) zero_le) ?_
    split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  · funext μ
    have hm' : r ≤ m := hrn.trans hm
    simp [zero_if_all_zero (fun k => vanishes_for_large_j_step_function_properties_3_3 hN i l hm' k), Nat.not_lt.mpr hm']

theorem constant_outside_support (hN : large_params_struct h η β r k₀) (i : ℕ) (l : Fin (ceiling_step_count β r + 1)) (j : ℕ) {μ : ℝ}
    (hμ : μ ∉ large_mu_set (scaled_height h)) : (Real.toNNReal (3 * scaled_height h * total_step_count β r) * (conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) l).iterative_join h η j μ +
        (if j < r then (exponential_interval_set h η k₀).indicator (fun _ => Real.toNNReal (30 * scaled_height h * total_step_count β r * η)) μ else 0)) = (Real.toNNReal (3 * scaled_height h * total_step_count β r) * (conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) (0 : Fin (ceiling_step_count β r + 1))).iterative_join h η j μ +
        (if j < r then (exponential_interval_set h η k₀).indicator (fun _ => Real.toNNReal (30 * scaled_height h * total_step_count β r * η)) μ else 0)) := by
  have hst : (conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) l).iterative_join h η j μ =
      (conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) ((0 : Fin (ceiling_step_count β r + 1)) : ℕ)).iterative_join h η j μ := by
    unfold grid_function_type.iterative_join
    split_ifs with h0
    · have hni := no_bad_index hN (exp_grid_bracket hN.h_pos hN.h_eta_pos_4 h0).1 hμ
      unfold conditional_transform
      simp only [hni, ↓reduceIte]
    · rfl
  rw [hst]

theorem lower_bound_outside_support (hN : large_params_struct h η β r k₀) (i j : ℕ) {μ : ℝ} (hμ : μ ∉ large_mu_set (scaled_height h)) (hj : j < r)
    (hc : (conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i)).iterative_join h η 0 μ ≠ 0) :
    3 * scaled_height h * ((2 * r : ℝ) + ceiling_step_count β r / 2) + μ * ceiling_step_count β r / 2 ≤
      (((Real.toNNReal (3 * scaled_height h * total_step_count β r) * (conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) (0 : Fin (ceiling_step_count β r + 1))).iterative_join h η j μ +
        (if j < r then (exponential_interval_set h η k₀).indicator (fun _ => Real.toNNReal (30 * scaled_height h * total_step_count β r * η)) μ else 0)) : ℝ≥0) : ℝ) := by
  have hh := hN.h_pos
  have hβ := hN.beta_bound_4
  have beta_ne_zero := hN.beta_pos_x
  have hμ0 : 0 < μ := by
    by_contra h0
    apply hc
    unfold grid_function_type.iterative_join
    simp only [h0, ↓reduceIte]
  obtain ⟨hlo, hhi⟩ := exp_grid_bracket hh hN.h_eta_pos_4 hμ0
  have hni := no_bad_index hN hlo hμ
  have hw : index_in_range η k₀ (⌈Real.log (μ / h) / η⌉ - 1) := by
    by_contra hw
    apply hc
    unfold grid_function_type.iterative_join
    simp only [hμ0, ↓reduceIte]
    unfold conditional_weight_function
    simp only [hni, hw, ↓reduceIte]
  have hmem : μ ∈ exponential_interval_set h η k₀ := by
    obtain ⟨from_membership, transfer_prop_a⟩ := hw
    refine ⟨lt_of_le_of_lt ?_ hlo, hhi.trans ?_⟩
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast from_membership) hN.h_eta_pos_4.le)) hh.le
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right ?_ hN.h_eta_pos_4.le)) hh.le
      have := Int.add_one_le_iff.mpr transfer_prop_a
      exact_mod_cast this
  have hst :
      (conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) ((0 : Fin (ceiling_step_count β r + 1)) : ℕ)).iterative_join h η j μ =
      Real.toNNReal ((2 - 4 / 5 * β) * ceiling_step_count β r / (3 * total_step_count β r)) := by
    unfold grid_function_type.iterative_join
    simp only [hμ0, ↓reduceIte]
    unfold conditional_transform
    simp only [hni, hw, hj, ↓reduceIte]
  rw [hst, Set.indicator_of_mem hmem]
  simp only [hj, ↓reduceIte]
  have ha : 0 < scaled_height h := by unfold scaled_height; linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have hw0 : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have h_delta_bound_3 : (0 : ℝ) < total_step_count β r := by unfold total_step_count; push_cast; positivity
  rw [NNReal.coe_add, NNReal.coe_mul,
    Real.coe_toNNReal _ (mul_pos (mul_pos (by norm_num) ha) h_delta_bound_3).le,
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg (by linarith) hw0) (by positivity)),
    Real.coe_toNNReal _ (mul_pos (mul_pos (mul_pos (by norm_num) ha) h_delta_bound_3) hN.h_eta_pos_4).le]
  have e1 : 3 * scaled_height h * (total_step_count β r : ℝ) * ((2 - 4 / 5 * β) * ceiling_step_count β r / (3 * total_step_count β r)) =
      scaled_height h * (2 - 4 / 5 * β) * ceiling_step_count β r := by
    field_simp
  rw [e1]
  have hr' : (1200 : ℝ) * r ≤ ceiling_step_count β r := by
    have h1 : 60 * (r : ℝ) / β ≤ ceiling_step_count β r := Nat.le_ceil _
    have h2 : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ beta_ne_zero]
      nlinarith
    linarith
  have hμ' : μ < 19 / 25 * scaled_height h := by
    simp only [large_mu_set, Set.mem_ofPred_eq, not_le] at hμ
    norm_num at hμ
    linarith
  have H1 : μ * ceiling_step_count β r ≤ 19 / 25 * scaled_height h * ceiling_step_count β r := mul_le_mul_of_nonneg_right hμ'.le hw0
  have H2 : scaled_height h * ceiling_step_count β r * β ≤ scaled_height h * ceiling_step_count β r * (1 / 20) :=
    mul_le_mul_of_nonneg_left hβ (mul_nonneg ha.le hw0)
  have ideal_generation_bounds : scaled_height h * (1200 * r) ≤ scaled_height h * ceiling_step_count β r := mul_le_mul_of_nonneg_left hr' ha.le
  have bounded_degree_and_evaluation_matrix : 0 ≤ 30 * scaled_height h * total_step_count β r * η :=
    (mul_pos (mul_pos (mul_pos (by norm_num) ha) h_delta_bound_3) hN.h_eta_pos_4).le
  have minimal_prime_bounds : 0 ≤ scaled_height h * r := mul_nonneg ha.le (by linarith)
  nlinarith

end spectral_character_approximation.main_sieve_estimate.step_function_properties
