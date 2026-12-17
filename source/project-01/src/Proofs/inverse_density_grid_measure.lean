module
public import Proofs.cone_pairing_decomposition
public import Proofs.growth_sequence_moments
import Proofs.add_circle_log_exp_map

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
open probabilistic_independence_bounds hiding boltzmann_factor
open measure_minkowski_constructions.growth_sequence_moments

variable {p : ℕ} {U : Set ℝ} {η l μ : ℝ} {g : ℝ → ℝ≥0}

instance is_finite_measure_grid_approximation_measure : IsFiniteMeasure (inverse_density_measure p) := by
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ico (1 : ℝ) p, 1) (by simp) ?_)
  refine setLIntegral_mono' measurableSet_Ico fun μ hμ => ?_
  exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)
theorem complement_zero_grid_approximation_measure : inverse_density_measure p (Set.Ico 1 (p : ℝ))ᶜ = 0 := embedding_homomorphism_construction.complement_zero_grid_approximation_measure
theorem countable_null {s : Set ℝ} (hs : s.Countable) : ∀ᵐ μ ∂inverse_density_measure p, μ ∉ s :=
  (withDensity_absolutelyContinuous _ _).ae_le (hs.ae_notMem _)

theorem lo_lt (hη : 0 < η) (hl : 0 < l) : lo η l < hi_embedding η l := by
  rw [lo, hi_embedding]
  nlinarith
theorem lo_interval_bounds (hη : 0 < η) (hl : 0 < l) (h : shift_join η l ⊆ Set.Ioo 2 (p / 2 : ℝ)) :
    2 ≤ lo η l ∧ hi_embedding η l ≤ p / 2 := (Set.Ioo_subset_Ioo_iff (lo_lt hη hl)).1 h
theorem holds_under_bounds_grid_approximation_measure (hp : 7 ≤ p) (hη : 0 < η) (eta_bound : η < 1 / 4) (hl : 0 < l) (h : 2 ≤ lo η l ∧ hi_embedding η l ≤ p / 2) :
    sieve_parameter_conditions p η l := by
  rw [lo, hi_embedding] at h
  exact ⟨hp, hη, eta_bound, by nlinarith [h.1], by nlinarith [h.2]⟩

theorem sum_eval_at_mu_in_support {Λ : Finset ℝ} (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi_embedding η l ≤ lo η l') (c : ℝ → ℝ≥0)
    (hl : l ∈ Λ) (hμ : μ ∈ shift_join η l) : (∑ l ∈ Λ, c l • interval_indicator_probabilistic_independence_bounds_2 η l) μ = c l := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
    simp [interval_indicator_probabilistic_independence_bounds_2, Set.indicator_of_notMem fun hμ' => e (cone_pairing_decomposition.indicator_support_separates hd hl' hl hμ' hμ)]]
  simp [interval_indicator_probabilistic_independence_bounds_2, hμ]
theorem sum_eval_zero_outside_support {Λ : Finset ℝ} (c : ℝ → ℝ≥0) (hμ : ∀ l ∈ Λ, μ ∉ shift_join η l) :
    (∑ l ∈ Λ, c l • interval_indicator_probabilistic_independence_bounds_2 η l) μ = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => by simp [interval_indicator_probabilistic_independence_bounds_2, hμ l hl]

def le_of_le_default (p : ℕ) (η : ℝ) : ℕ := ⌈p / (boltzmann_factor η - 1)⌉₊
open Classical in
def canonical_chain (p : ℕ) (U : Set ℝ) (η : ℝ) : Finset ℝ :=
  ((Finset.range (le_of_le_default p η)).image (sequence_term 1 η 2)).filter fun l => shift_join η l ⊆ U
def hensel_derivative_val_one_factorization (p : ℕ) (U : Set ℝ) (η : ℝ) (g : ℝ → ℝ≥0) : ℝ → ℝ≥0 := ∑ l ∈ canonical_chain p U η, g (lo η l) • interval_indicator_probabilistic_independence_bounds_2 η l

theorem grid_element_support_in_U (hl : l ∈ canonical_chain p U η) : shift_join η l ⊆ U := by
  classical exact (Finset.mem_filter.1 hl).2
theorem kernel_nonempty (hl : l ∈ canonical_chain p U η) : ∃ k, sequence_term 1 η 2 k = l := by
  classical
  obtain ⟨k, -, e⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
  exact ⟨k, e⟩
theorem approximation_vanishes_outside_U (hμ : μ ∉ U) : hensel_derivative_val_one_factorization p U η g μ = 0 :=
  sum_eval_zero_outside_support _ fun _ hl h => hμ (grid_element_support_in_U hl h)

section step_function_is_staircase
variable (hη : 0 < η) (eta_bound : η < 1 / 4)
include hη eta_bound

theorem grid_elements_positive (hl : l ∈ canonical_chain p U η) : 0 < l := by
  obtain ⟨k, rfl⟩ := kernel_nonempty hl
  have := one_pos.trans (growth_factor_and_f_bounds hη eta_bound).1
  exact div_pos (by positivity) (by linarith)
theorem grid_ordering_condition : ∀ l ∈ canonical_chain p U η, ∀ l' ∈ canonical_chain p U η, l < l' → hi_embedding η l ≤ lo η l' := by
  intro l hl l' hl' h
  obtain ⟨k, rfl⟩ := kernel_nonempty hl
  obtain ⟨k', rfl⟩ := kernel_nonempty hl'
  rw [upper_endpoint_of_sequence_term, lower_endpoint_of_sequence_term eta_bound]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (growth_factor_and_f_bounds hη eta_bound).1.le
    ((sequence_term_strict_mono (by norm_num) hη eta_bound two_pos).lt_iff_lt.1 h)) (by norm_num)
theorem grid_satisfies_partition_property (hp : 7 ≤ p) (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η (canonical_chain p U η) :=
  ⟨fun _ hl => holds_under_bounds_grid_approximation_measure hp hη eta_bound (grid_elements_positive hη eta_bound hl)
    (lo_interval_bounds hη (grid_elements_positive hη eta_bound hl) ((grid_element_support_in_U hl).trans hU)), grid_ordering_condition hη eta_bound⟩

theorem p_leq_ratio_pow_threshold : (p : ℝ) ≤ boltzmann_factor η ^ le_of_le_default p η := by
  have r := (growth_factor_and_f_bounds hη eta_bound).1
  have many : p / (boltzmann_factor η - 1) ≤ le_of_le_default p η := Nat.le_ceil _
  rw [div_le_iff₀ (by linarith)] at many
  linarith [one_add_mul_sub_le_pow (a := boltzmann_factor η) (by linarith) (le_of_le_default p η)]

theorem approximation_matches_g_near_mu (hμ : μ ∈ Set.Ioo 2 (p / 2 : ℝ)) (off : ∀ k : ℕ, μ ≠ 2 * boltzmann_factor η ^ k)
    (ball : Metric.closedBall μ (η * μ) ⊆ U) : ∃ x, dist x μ ≤ η * μ ∧ hensel_derivative_val_one_factorization p U η g μ = g x := by
  classical
  obtain ⟨r₁, r₂, -⟩ := growth_factor_and_f_bounds hη eta_bound
  obtain ⟨k, low, high⟩ := exists_nat_pow_near (x := μ / 2) (by linarith [hμ.1]) r₁
  have pos : 0 < boltzmann_factor η ^ k := by positivity
  have h_lo_eq_a : lo η (sequence_term 1 η 2 k) = 2 * boltzmann_factor η ^ k := by rw [lower_endpoint_of_sequence_term eta_bound, one_mul]
  have h_embedding_eq_2 : hi_embedding η (sequence_term 1 η 2 k) = 2 * boltzmann_factor η ^ (k + 1) := by rw [upper_endpoint_of_sequence_term, one_mul]
  have mem : μ ∈ shift_join η (sequence_term 1 η 2 k) := by
    rw [shift_join, h_lo_eq_a, h_embedding_eq_2]
    exact ⟨lt_of_le_of_ne (by linarith) (off k).symm, by linarith⟩
  have short : 2 * boltzmann_factor η ^ (k + 1) - 2 * boltzmann_factor η ^ k ≤ η * μ := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le, mul_le_mul_of_nonneg_left low hη.le]
  have lt : k < le_of_le_default p η := by
    refine (pow_lt_pow_iff_right₀ r₁).1 (lt_of_lt_of_le ?_ (p_leq_ratio_pow_threshold hη eta_bound))
    linarith [hμ.1, hμ.2]
  have sub : shift_join η (sequence_term 1 η 2 k) ⊆ U := fun x hx => ball (by
    rw [shift_join, h_lo_eq_a, h_embedding_eq_2] at hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2])
  refine ⟨_, ?_, sum_eval_at_mu_in_support (grid_ordering_condition hη eta_bound) _
    (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 lt), sub⟩) mem⟩
  rw [h_lo_eq_a, Real.dist_eq, abs_le]
  constructor <;> nlinarith [hμ.1]

theorem chain_antitone (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) {C : ℝ≥0} (hC : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C) (μ : ℝ) :
    hensel_derivative_val_one_factorization p U η g μ ≤ C := by
  by_cases hμ : ∃ l ∈ canonical_chain p U η, μ ∈ shift_join η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    obtain ⟨low, high⟩ := lo_interval_bounds hη (grid_elements_positive hη eta_bound hl) ((grid_element_support_in_U hl).trans hU)
    refine (sum_eval_at_mu_in_support (grid_ordering_condition hη eta_bound) _ hl hμ).trans_le (hC _ ⟨by linarith, ?_⟩)
    linarith [hμ.1, hμ.2]
  · exact (sum_eval_zero_outside_support _ fun l hl h => hμ ⟨l, hl, h⟩).trans_le zero_le
end step_function_is_staircase

def digit_weight (n : ℕ) : ℝ := 1 / (n + 1) / 5
theorem seq_positive (n : ℕ) : 0 < digit_weight n := by unfold digit_weight; positivity
theorem seq_bounded_by_quarter (n : ℕ) : digit_weight n < 1 / 4 := by
  have : 1 / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  rw [digit_weight]
  linarith
theorem seq_tendsto_zero : Tendsto digit_weight atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 5
  rwa [zero_div] at this

theorem step_val_tendsto (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (off : ∀ n k : ℕ, μ ≠ 2 * boltzmann_factor (digit_weight n) ^ k) :
    Tendsto (fun n => hensel_derivative_val_one_factorization p U (digit_weight n) g μ) atTop (𝓝 (U.indicator g μ)) := by
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ]
    refine tendsto_def.2 fun V hV => ?_
    obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem (hU.mem_nhds hμ) (hg.continuousAt.preimage_mem_nhds hV))
    have small : Tendsto (fun n => digit_weight n * μ) atTop (𝓝 0) := by simpa using seq_tendsto_zero.mul_const μ
    filter_upwards [small.eventually_le_const hr] with n hn
    obtain ⟨x, hx, e⟩ := approximation_matches_g_near_mu (g := g) (seq_positive n) (seq_bounded_by_quarter n) (hU' hμ) (off n)
      ((Metric.closedBall_subset_closedBall hn).trans (sub.trans Set.inter_subset_left))
    rw [Set.mem_preimage, e]
    exact (sub (hx.trans hn)).2
  · simp only [approximation_vanishes_outside_U hμ, Set.indicator_of_notMem hμ, tendsto_const_nhds]

variable [Fact p.Prime]
theorem approximation_satisfies_property : measurable_bdd_above_condition p (hensel_derivative_val_one_factorization p U η g) := cone_pairing_decomposition.sum_of_units_is_unit fun l _ => (satisfies_probabilistic_independence_bounds_3 η l).smul _

theorem chi_integral_tendsto (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (hg' : measurable_bdd_above_condition p g) :
    Tendsto (fun n => ∫ μ, ((U.indicator g μ : ℝ≥0) - hensel_derivative_val_one_factorization p U (digit_weight n) g μ : ℝ) ^ 2 ∂inverse_density_measure p) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hg'.2
  have hC' : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
  have lim := tendsto_integral_of_dominated_convergence (μ := inverse_density_measure p) (f := fun _ => (0 : ℝ))
    (F := fun n μ => ((U.indicator g μ : ℝ≥0) - hensel_derivative_val_one_factorization p U (digit_weight n) g μ : ℝ) ^ 2) (fun _ => (C : ℝ) ^ 2)
    (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
  · simpa using lim
  · exact (((hg'.1.indicator hU.measurableSet).coe_nnreal_real.sub
      approximation_satisfies_property.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
  · filter_upwards [mem_ae_iff.2 (complement_zero_grid_approximation_measure (p := p))] with μ hμ
    have h₁ : ((U.indicator g μ : ℝ≥0) : ℝ) ≤ C := (Set.indicator_le_self U g μ).trans (hC' μ hμ)
    have h₂ : (hensel_derivative_val_one_factorization p U (digit_weight n) g μ : ℝ) ≤ C := chain_antitone (seq_positive n) (seq_bounded_by_quarter n) hU' hC' μ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine sq_le_sq' ?_ ?_ <;> linarith [(U.indicator g μ).coe_nonneg, (hensel_derivative_val_one_factorization p U (digit_weight n) g μ).coe_nonneg]
  · filter_upwards [countable_null (p := p)
      (Set.countable_range fun q : ℕ × ℕ => 2 * boltzmann_factor (digit_weight q.1) ^ q.2)] with μ hμ
    have := NNReal.tendsto_coe.2 (step_val_tendsto hU hU' hg fun n k e => hμ ⟨(n, k), e.symm⟩)
    simpa using (this.const_sub ((U.indicator g μ : ℝ≥0) : ℝ)).pow 2

theorem pairing_extension (hp : 7 ≤ p) (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (hg' : measurable_bdd_above_condition p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ ∧ (∀ l ∈ Λ, shift_join η l ⊆ U) ∧
      ∫ μ, ((U.indicator g μ : ℝ≥0) - (∑ l ∈ Λ, g (lo η l) • interval_indicator_probabilistic_independence_bounds_2 η l) μ : ℝ) ^ 2 ∂inverse_density_measure p < ε := by
  obtain ⟨n, submodule_family_from_aux, close⟩ := ((seq_tendsto_zero.eventually_lt_const hε).and
    ((chi_integral_tendsto hU hU' hg hg').eventually_lt_const hε)).exists
  exact ⟨digit_weight n, canonical_chain p U (digit_weight n), submodule_family_from_aux, grid_satisfies_partition_property (seq_positive n) (seq_bounded_by_quarter n) hp hU',
    fun _ => grid_element_support_in_U, close⟩

end entropy_decomposition_determinant.module_map_teichmuller.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
