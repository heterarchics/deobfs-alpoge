module
public import Proofs.cone_pairing_decomposition
public import Proofs.geometric_growth_sequence
import Proofs.add_circle_log_map

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
open probabilistic_independence_bounds hiding slope_to_one_point
open measure_minkowski_constructions.growth_sequence_moments

variable {p : ℕ} {U : Set ℝ} {η l μ : ℝ} {g : ℝ → ℝ≥0}

instance cone_measure_is_finite : IsFiniteMeasure (inverse_measure_on_Ico p) := by
  refine isFiniteMeasure_withDensity
    (ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ico (1 : ℝ) p, 1) (by simp) ?_)
  exact setLIntegral_mono' measurableSet_Ico fun μ hμ =>
    ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)

theorem support_in_Ico : inverse_measure_on_Ico p (Set.Ico 1 (p : ℝ))ᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ico)

theorem p_adic_measure_countable_null {s : Set ℝ} (hs : s.Countable) : ∀ᵐ μ ∂inverse_measure_on_Ico p, μ ∉ s :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae (hs.ae_notMem _))

theorem lo_lt_hi (hη : 0 < η) (hl : 0 < l) : lo η l < hi_expand η l := by
  unfold lo hi_expand; nlinarith

theorem interval_within_Ioo (hη : 0 < η) (hl : 0 < l) (h : shift_join η l ⊆ Set.Ioo 1 (p : ℝ)) :
    1 ≤ lo η l ∧ hi_expand η l ≤ p :=
  (Set.Ioo_subset_Ioo_iff (lo_lt_hi hη hl)).1 h

theorem construct_grid_approximation_measure (hp : 7 ≤ p) (hη : 0 < η) (eta_bound : η < 1 / 4) (_hl : 0 < l)
    (h : 1 ≤ lo η l ∧ hi_expand η l ≤ p) : valid_params_probabilistic_independence_bounds p η l where
  prime_bound_2 := hp
  eta_pos := hη
  eta_lt_quarter := eta_bound
  lo_bound := h.1
  hip := h.2

theorem partition_of_identity_grid_approximation_measure {Λ : Finset ℝ} (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi_expand η l ≤ lo η l')
    (c : ℝ → ℝ≥0) (hl : l ∈ Λ) (hμ : μ ∈ shift_join η l) : (∑ l ∈ Λ, c l • interval_indicator_probabilistic_independence_bounds_3 η l) μ = c l := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl]
  · simp [interval_indicator_probabilistic_independence_bounds_3, hμ]
  intro l' hl' ne
  have out : μ ∉ shift_join η l' := fun h => by
    rcases ne.lt_or_gt with lt | lt
    · linarith [hd l' hl' l hl lt, hμ.1, h.2]
    · linarith [hd l hl l' hl' lt, hμ.2, h.1]
  simp [interval_indicator_probabilistic_independence_bounds_3, out]

theorem sum_eval_zero_outside_support {Λ : Finset ℝ} (c : ℝ → ℝ≥0) (hμ : ∀ l ∈ Λ, μ ∉ shift_join η l) :
    (∑ l ∈ Λ, c l • interval_indicator_probabilistic_independence_bounds_3 η l) μ = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => by simp [interval_indicator_probabilistic_independence_bounds_3, hμ l hl]

def color_count (p : ℕ) (η : ℝ) : ℕ := ⌈p / (slope_to_one_point η - 1)⌉₊
open Classical in
def index_block (p : ℕ) (U : Set ℝ) (η : ℝ) : Finset ℝ :=
  ((Finset.range (color_count p η)).image (sequence_term 1 η 1)).filter fun l => shift_join η l ⊆ U
def nat_cast_shift (p : ℕ) (U : Set ℝ) (η : ℝ) (g : ℝ → ℝ≥0) : ℝ → ℝ≥0 :=
  ∑ l ∈ index_block p U η, g (lo η l) • interval_indicator_probabilistic_independence_bounds_3 η l

open Classical in
theorem filtered_index_interval_subset (hl : l ∈ index_block p U η) : shift_join η l ⊆ U := (Finset.mem_filter.1 hl).2

open Classical in
theorem exists_minimizing_point (hl : l ∈ index_block p U η) : ∃ k, sequence_term 1 η 1 k = l := by
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
  exact ⟨k, hk⟩

theorem approximation_zero_outside_U (hμ : μ ∉ U) : nat_cast_shift p U η g μ = 0 :=
  sum_eval_zero_outside_support (fun l => g (lo η l)) fun _ hl h => hμ (filtered_index_interval_subset hl h)

section step_function_is_staircase
variable (hη : 0 < η) (eta_bound : η < 1 / 4)
include hη eta_bound

theorem measure_is_positive (hl : l ∈ index_block p U η) : 0 < l := by
  obtain ⟨k, rfl⟩ := exists_minimizing_point hl
  have := pow_pos (zero_lt_one.trans (eta_function_bounds_growth_sequence_moments hη eta_bound).1) k
  exact div_pos (by linarith) (by linarith)

theorem block_membership_unique : ∀ l ∈ index_block p U η, ∀ l' ∈ index_block p U η, l < l' → hi_expand η l ≤ lo η l' := by
  intro l hl l' hl' lt
  obtain ⟨k, rfl⟩ := exists_minimizing_point hl
  obtain ⟨k', rfl⟩ := exists_minimizing_point hl'
  rw [of_step_equals_theta_L_times_power, lo_of_step_equals_theta_L_times_power eta_bound]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (eta_function_bounds_growth_sequence_moments hη eta_bound).1.le ?_) (by norm_num)
  exact (step_function_strictly_monotone (θ := 1) (by norm_num) hη eta_bound one_pos).lt_iff_lt.1 lt

theorem set_satisfies_partition_property (hp : 7 ≤ p) (hU : U ⊆ Set.Ioo 1 (p : ℝ)) :
    cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η (index_block p U η) :=
  ⟨fun _ hl => construct_grid_approximation_measure hp hη eta_bound (measure_is_positive hη eta_bound hl)
    (interval_within_Ioo hη (measure_is_positive hη eta_bound hl) ((filtered_index_interval_subset hl).trans hU)), block_membership_unique hη eta_bound⟩

theorem p_le_base_pow_exponent : (p : ℝ) ≤ slope_to_one_point η ^ color_count p η := by
  have r := (eta_function_bounds_growth_sequence_moments hη eta_bound).1
  have hn := (div_le_iff₀ (sub_pos.2 r)).1 (Nat.le_ceil ((p : ℝ) / (slope_to_one_point η - 1)))
  have hb := one_add_mul_le_pow (a := slope_to_one_point η - 1) (by linarith) (color_count p η)
  rw [add_sub_cancel] at hb
  unfold color_count at hb ⊢
  linarith

theorem approximation_local_agreement (hμ : μ ∈ Set.Ioo 1 (p : ℝ)) (off : ∀ k : ℕ, μ ≠ slope_to_one_point η ^ k)
    (ball : Metric.closedBall μ (η * μ) ⊆ U) : ∃ x, dist x μ ≤ η * μ ∧ nat_cast_shift p U η g μ = g x := by
  obtain ⟨r1, r2, -⟩ := eta_function_bounds_growth_sequence_moments hη eta_bound
  obtain ⟨k, from_membership, transfer_prop_a⟩ := exists_nat_pow_near (x := μ) hμ.1.le r1
  have below : slope_to_one_point η ^ k < μ := lt_of_le_of_ne from_membership (off k).symm
  have len : 1 * 1 * slope_to_one_point η ^ (k + 1) - 1 * 1 * slope_to_one_point η ^ k ≤ η * μ := by
    rw [pow_succ]; nlinarith [pow_pos (zero_lt_one.trans r1) k]
  have mem : μ ∈ shift_join η (sequence_term 1 η 1 k) := by
    rw [shift_join, lo_of_step_equals_theta_L_times_power eta_bound, of_step_equals_theta_L_times_power]; exact ⟨by linarith, by linarith⟩
  have sub : shift_join η (sequence_term 1 η 1 k) ⊆ U := fun x hx => by
    rw [shift_join, lo_of_step_equals_theta_L_times_power eta_bound, of_step_equals_theta_L_times_power] at hx
    refine ball (Metric.mem_closedBall.2 ?_)
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2]
  have mk_pair_from_group_elem : k < color_count p η := by
    by_contra h
    linarith [pow_le_pow_right₀ r1.le (not_lt.1 h), p_le_base_pow_exponent hη eta_bound (p := p), hμ.2,
      (p.cast_nonneg : (0 : ℝ) ≤ p)]
  refine ⟨lo η (sequence_term 1 η 1 k), ?_,
    partition_of_identity_grid_approximation_measure (block_membership_unique hη eta_bound) (fun l => g (lo η l)) ?_ mem⟩
  · rw [lo_of_step_equals_theta_L_times_power eta_bound, Real.dist_eq, abs_le]; constructor <;> linarith
  · classical exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨k, Finset.mem_range.2 mk_pair_from_group_elem, rfl⟩, sub⟩

theorem difference_lower_bound (hU : U ⊆ Set.Ioo 1 (p : ℝ)) {C : ℝ≥0} (hC : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C)
    (μ : ℝ) : nat_cast_shift p U η g μ ≤ C := by
  by_cases h : ∃ l ∈ index_block p U η, μ ∈ shift_join η l
  · obtain ⟨l, hl, hμ⟩ := h
    have e := interval_within_Ioo hη (measure_is_positive hη eta_bound hl) ((filtered_index_interval_subset hl).trans hU)
    have log_house := lo_lt_hi hη (measure_is_positive hη eta_bound hl)
    exact (show nat_cast_shift p U η g μ = g (lo η l) from
      partition_of_identity_grid_approximation_measure (block_membership_unique hη eta_bound) _ hl hμ).trans_le (hC _ ⟨by linarith, by linarith⟩)
  · simp only [not_exists, not_and] at h
    exact (show nat_cast_shift p U η g μ = 0 from sum_eval_zero_outside_support _ h).trans_le zero_le

end step_function_is_staircase

def eta_decay_rate (n : ℕ) : ℝ := 1 / (n + 1) / 5
theorem eta_n_positive (n : ℕ) : 0 < eta_decay_rate n := by unfold eta_decay_rate; positivity

theorem eta_n_bounded_by_quarter (n : ℕ) : eta_decay_rate n < 1 / 4 := by
  have : 1 / ((n : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
  unfold eta_decay_rate; linarith

theorem eta_n_tends_to_zero : Tendsto eta_decay_rate atTop (𝓝 0) := by
  show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) / 5) atTop (𝓝 0)
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (5 : ℝ)

theorem step_continuity (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ)) (hg : Continuous g)
    (off : ∀ n k : ℕ, μ ≠ slope_to_one_point (eta_decay_rate n) ^ k) :
    Tendsto (fun n => nat_cast_shift p U (eta_decay_rate n) g μ) atTop (𝓝 (U.indicator g μ)) := by
  by_cases hμU : μ ∈ U
  swap
  · simp only [Set.indicator_of_notMem hμU, approximation_zero_outside_U hμU]; exact tendsto_const_nhds
  rw [Set.indicator_of_mem hμU, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU μ hμU
  obtain ⟨δ, hδ, h_delta_g_le⟩ := Metric.continuous_iff.1 hg μ ε hε
  have small : Tendsto (fun n => eta_decay_rate n * μ) atTop (𝓝 0) := by
    simpa using eta_n_tends_to_zero.mul_const μ
  filter_upwards [small.eventually (gt_mem_nhds (lt_min hδ hr))] with n hn
  obtain ⟨x, hx, he⟩ := approximation_local_agreement (g := g) (eta_n_positive n) (eta_n_bounded_by_quarter n) (hU' hμU) (off n)
    ((Metric.closedBall_subset_ball (hn.trans_le (min_le_right _ _))).trans hball)
  rw [he]; exact h_delta_g_le x (hx.trans_lt (hn.trans_le (min_le_left _ _)))

variable [Fact p.Prime]
theorem approximation_inherits_property : measurable_bdd_above_on_Ico p (nat_cast_shift p U η g) :=
  Finset.sum_induction _ (measurable_bdd_above_on_Ico p) (fun _ _ h h' => h.add h') (measurable_bdd_above_on_Ico.const 0)
    fun l _ => (indicator_measure_property η l).smul _

theorem chi_integral_tendsto_limit (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ)) (hg : Continuous g)
    (hg' : measurable_bdd_above_on_Ico p g) :
    Tendsto (fun n => ∫ μ, ((U.indicator g μ : ℝ≥0) - nat_cast_shift p U (eta_decay_rate n) g μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hg'.2
  have hC' : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
  have ha : ∀ μ, U.indicator g μ ≤ C := fun μ => Set.indicator_apply_le'
    (fun h => hC' μ ⟨by linarith [(hU' h).1], by linarith [(hU' h).1, (hU' h).2]⟩) fun _ => zero_le
  rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _, (0 : ℝ) ∂inverse_measure_on_Ico p) by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => (C : ℝ) ^ 2) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun μ => ?_) ?_
  · exact (((hg.measurable.indicator hU.measurableSet).coe_nnreal_real.sub
      (approximation_inherits_property (p := p)).1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
  · have a := NNReal.coe_le_coe.2 (ha μ)
    have b := NNReal.coe_le_coe.2 (difference_lower_bound (eta_n_positive n) (eta_n_bounded_by_quarter n) hU' hC' μ)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [NNReal.coe_nonneg (U.indicator g μ)])
      (by linarith [NNReal.coe_nonneg (nat_cast_shift p U (eta_decay_rate n) g μ)])
  · filter_upwards [p_adic_measure_countable_null (p := p)
      (Set.countable_range fun q : ℕ × ℕ => slope_to_one_point (eta_decay_rate q.1) ^ q.2)] with μ hμ
    have t := NNReal.tendsto_coe.2 (step_continuity hU hU' hg fun n k h => hμ ⟨(n, k), h.symm⟩)
    simpa using ((tendsto_const_nhds (x := ((U.indicator g μ : ℝ≥0) : ℝ))).sub t).pow 2

theorem exists_step_function_coupling (hp : 7 ≤ p) (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ))
    (hg : Continuous g) (hg' : measurable_bdd_above_on_Ico p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ ∧ (∀ l ∈ Λ, shift_join η l ⊆ U) ∧
      ∫ μ, ((U.indicator g μ : ℝ≥0) - (∑ l ∈ Λ, g (lo η l) • interval_indicator_probabilistic_independence_bounds_3 η l) μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p < ε := by
  obtain ⟨n, h1, h2⟩ := ((eta_n_tends_to_zero.eventually (gt_mem_nhds hε)).and
    ((chi_integral_tendsto_limit hU hU' hg hg').eventually (gt_mem_nhds hε))).exists
  exact ⟨eta_decay_rate n, _, h1, set_satisfies_partition_property (eta_n_positive n) (eta_n_bounded_by_quarter n) hp hU', fun _ => filtered_index_interval_subset, h2⟩

end entropy_decomposition_determinant.module_map_teichmuller.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
