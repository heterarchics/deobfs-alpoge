module
public import Proofs.capped_ratio_index
public import Proofs.langlands_sequence_bounds
public import Proofs.langlands_t_sequence_bounds
public import Proofs.sequence_bounds_monotone
public import Proofs.matrix_sieve_construction
public import Proofs.error_bound_vanishing
public import Proofs.component_measurability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.sequence_construction_and_weighted_identities
open langlands_T_sequence_bounds additive_combinatorics_sieve.error_bound_vanishing_sequences

def complement_weight (t μ : ℝ) : ℝ := capped_ratio t μ

def build_lattice_element (lam μ : ℝ) : ℝ := uncapped_ratio lam μ

def cast_om_to_real (om : ℕ → ℝ → ℝ≥0) (μ : ℝ) : ℕ → ℝ := fun j => (om j μ : ℝ)

def step_at_integer (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if 0 < μ then (f e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) i).toNNReal else 0

def pS (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  step_at_integer (fun e al build_lattice_element ω => langlands_T_sequence_bounds.p e al build_lattice_element ω n) t lam e om

def q_sequence (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  step_at_integer (fun e al build_lattice_element ω => langlands_T_sequence_bounds.q e al build_lattice_element ω n) t lam e om

def w_sequence (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  step_at_integer (fun e al build_lattice_element ω => langlands_T_sequence_bounds.combined_left_adjustment e al build_lattice_element ω n) t lam e om

def sequence_x (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  step_at_integer (fun e al build_lattice_element ω => langlands_T_sequence_bounds.combined_right_adjustment e al build_lattice_element ω n) t lam e om

def shifted_by_half_sequence_construction_and_weighted_identities_2 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  step_at_integer (fun e al build_lattice_element ω i => if i < n then langlands_T_sequence_bounds.left_endpoint e al build_lattice_element ω n i - 1 / 2 else 0) t lam e om

def shifted_by_half_sequence_construction_and_weighted_identities_3 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  step_at_integer (fun e al build_lattice_element ω i => if i < n then langlands_T_sequence_bounds.max_of_equivariance_maps e al build_lattice_element ω n i - 1 / 2 else 0) t lam e om

def truncated_a_prime (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  step_at_integer (fun e al build_lattice_element ω i => if i ≤ n then langlands_T_sequence_bounds.a' e al build_lattice_element ω n i else 0) t lam e om

def truncated_c_prime (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  step_at_integer (fun e al build_lattice_element ω i => if i < n then langlands_T_sequence_bounds.c' e al build_lattice_element ω n i else 0) t lam e om

structure hypothesis_bundle_sequence_construction_and_weighted_identities (t lam e S : ℝ) (k i₀ n : ℕ) (om : ℕ → ℝ → ℝ≥0) : Prop where
  good_regime_t_positive : 0 < t
  k_pos : 1 ≤ k
  log_sum_expansion : lam = k * t
  chain_edge_lengths_positive : 0 < e
  linear_log_cubic_bound : e ≤ 1 / 4
  h_threshold_8 : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n
  iterative_join : decreasing_truncated_sequence_prop i₀ om
  product_bound_approximation_growth_bounds : ∀ i μ, (om i μ : ℝ) ≤ S
  h_om_monotone : ∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (adjusted_difference t lam μ) 0

variable {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

private lemma measurability_of_key_functions (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) :
    (Measurable fun μ => complement_weight t μ) ∧ (Measurable fun μ => build_lattice_element lam μ) ∧
      ∀ i, Measurable fun μ => cast_om_to_real om μ i :=
  ⟨measurable_const.min ((measurable_id'.max measurable_const).div_const t),
    (measurable_id'.max measurable_const).div_const lam, fun i => (h.iterative_join.1 i).coe_nnreal_real⟩

private lemma from_bounded_monotone (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (N : ℕ)
    (B : ℝ) (hm : ∀ i, Measurable fun μ => f e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) i)
    (hB : ∀ i μ, 0 < μ → f e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) i ≤ B)
    (hmono : ∀ i μ, 0 < μ → f e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) (i + 1) ≤
      max (f e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) i) 0)
    (hz : ∀ i μ, 0 < μ → N ≤ i → f e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) i ≤ 0) :
    decreasing_truncated_sequence_prop N (step_at_integer f t lam e om) := by
  refine ⟨fun i => ?_, ⟨B.toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (hm i).real_toNNReal
      measurable_const
  · unfold step_at_integer
    split_ifs with hμ
    · exact Real.toNNReal_le_toNNReal (hB i μ hμ)
    · exact bot_le
  · unfold step_at_integer
    split_ifs with hμ
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal', Real.coe_toNNReal']
      exact max_le (hmono i μ hμ) (le_max_right _ _)
    · exact le_rfl
  · funext μ
    simp only [step_at_integer, Pi.zero_apply]
    split_ifs with hμ
    · exact Real.toNNReal_of_nonpos (hz i μ hμ hi)
    · rfl

private lemma evaluates_to_max_zero (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) {μ : ℝ}
    (hμ : 0 < μ) : (step_at_integer f t lam e om i μ : ℝ) = max (f e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) i) 0 := by
  simp only [step_at_integer, if_pos hμ, Real.coe_toNNReal']

private lemma upper_bound_sequence_construction_and_weighted_identities (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) (μ B : ℝ)
    (hB0 : 0 ≤ B) (hB : 0 < μ → f e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) i ≤ B) :
    (step_at_integer f t lam e om i μ : ℝ) ≤ B := by
  unfold step_at_integer
  split_ifs with hμ
  · rw [Real.coe_toNNReal']
    exact max_le (hB hμ) hB0
  · simpa using hB0

private lemma lam_is_positive (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) : 0 < lam := by
  have ht := h.good_regime_t_positive
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  rw [h.log_sum_expansion]
  nlinarith

private lemma at_most_one_sequence_construction_and_weighted_identities (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) (μ : ℝ) : adjusted_difference t lam μ ≤ 1 := by
  have h1 : capped_ratio t μ ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ uncapped_ratio lam μ := div_nonneg (le_max_right _ _) (lam_is_positive h).le
  unfold adjusted_difference
  linarith

theorem holds_sequence_construction_and_weighted_identities (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    langlands_T_sequence_bounds.hypotheses e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) n i₀ := by
  have ht := h.good_regime_t_positive
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  have is_homogeneous : 0 < lam := by rw [h.log_sum_expansion]; nlinarith
  refine ⟨h.chain_edge_lengths_positive, h.linear_log_cubic_bound, ?_, min_le_left _ _, ?_, fun i => (om i μ).2, ?_, fun i hi => ?_,
    fun i => h.h_om_monotone i μ, h.h_threshold_8⟩
  · exact le_min zero_le_one (div_nonneg (le_max_right _ _) ht.le)
  · exact div_pos (lt_max_of_lt_left hμ) is_homogeneous
  · exact antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.iterative_join.2.2.1 i μ)
  · simp [cast_om_to_real, h.iterative_join.2.2.2 i hi]

theorem pS_and_helpers_equal_reference_quantities (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) (i : ℕ) :
    (pS t lam e om n i μ : ℝ) = langlands_T_sequence_bounds.p e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) n i ∧
    (q_sequence t lam e om n i μ : ℝ) = langlands_T_sequence_bounds.q e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) n i ∧
    (i < n → (w_sequence t lam e om n i μ : ℝ) = langlands_T_sequence_bounds.combined_left_adjustment e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) n i ∧
      (sequence_x t lam e om n i μ : ℝ) = langlands_T_sequence_bounds.combined_right_adjustment e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) n i ∧
      (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n i μ : ℝ) = langlands_T_sequence_bounds.left_endpoint e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) n i - 1 / 2 ∧
      (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n i μ : ℝ) = langlands_T_sequence_bounds.max_of_equivariance_maps e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) n i - 1 / 2 ∧
      (truncated_c_prime t lam e om n i μ : ℝ) = langlands_T_sequence_bounds.c' e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) n i) ∧
    (i ≤ n → (truncated_a_prime t lam e om n i μ : ℝ) = langlands_T_sequence_bounds.a' e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) n i) := by
  have H := holds_sequence_construction_and_weighted_identities h hμ
  obtain ⟨zero_character_bounded_denominator, hqp, -, -⟩ := langlands_T_sequence_bounds.q_p_chain_of_inequalities H i
  have hw := H.omega_nonneg i
  simp only [pS, q_sequence, w_sequence, sequence_x, shifted_by_half_sequence_construction_and_weighted_identities_2, shifted_by_half_sequence_construction_and_weighted_identities_3, truncated_c_prime, truncated_a_prime, evaluates_to_max_zero _ _ _ _ _ _ hμ]
  refine ⟨max_eq_left (by linarith), max_eq_left zero_character_bounded_denominator, fun hi => ?_, fun hi => ?_⟩
  · obtain ⟨hX, hY, -, -⟩ := langlands_T_sequence_bounds.sequence_bounds_and_monotonicity H i hi
    obtain ⟨x_eq_phi_zero, h_eval_nonzero⟩ := langlands_T_sequence_bounds.max_difference_identification H i hi
    simp only [if_pos hi]
    refine ⟨max_eq_left ?_, max_eq_left ?_, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left ?_⟩
    · rw [← x_eq_phi_zero]
      exact le_max_right _ _
    · rw [← h_eval_nonzero]
      exact le_max_right _ _
    · unfold langlands_T_sequence_bounds.c'
      linarith
  · simp only [if_pos hi]
    refine max_eq_left ?_
    unfold langlands_T_sequence_bounds.a'
    linarith

theorem for_pS_and_helpers (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) :
    decreasing_truncated_sequence_prop n (pS t lam e om n) ∧ decreasing_truncated_sequence_prop n (q_sequence t lam e om n) ∧ decreasing_truncated_sequence_prop n (w_sequence t lam e om n) ∧
      decreasing_truncated_sequence_prop n (sequence_x t lam e om n) := by
  obtain ⟨hA, hP, hW⟩ := measurability_of_key_functions h
  have hS : ∀ μ i, cast_om_to_real om μ i ≤ S := fun μ i => h.product_bound_approximation_growth_bounds i μ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine from_bounded_monotone (fun e al build_lattice_element ω => langlands_T_sequence_bounds.p e al build_lattice_element ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_p_component hA hP hW i) (fun i μ hμ => ?_)
      (fun i μ hμ => le_max_of_le_left (p_sequence_nonincreasing (holds_sequence_construction_and_weighted_identities h hμ) i))
      (fun i μ hμ hi => (p_vanishes_beyond_n (holds_sequence_construction_and_weighted_identities h hμ) hi).le)
    exact (langlands_T_sequence_bounds.q_p_chain_of_inequalities (holds_sequence_construction_and_weighted_identities h hμ) i).2.2.1.trans (n_le_S_plus_one_plus_n (holds_sequence_construction_and_weighted_identities h hμ) (hS μ))
  · refine from_bounded_monotone (fun e al build_lattice_element ω => langlands_T_sequence_bounds.q e al build_lattice_element ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_q_component hA hP hW i) (fun i μ hμ => ?_)
      (fun i μ hμ => le_max_of_le_left (q_sequence_nonincreasing (holds_sequence_construction_and_weighted_identities h hμ) i))
      (fun i μ hμ hi => (q_vanishes_beyond_n (holds_sequence_construction_and_weighted_identities h hμ) hi).le)
    exact ((langlands_T_sequence_bounds.q_p_chain_of_inequalities (holds_sequence_construction_and_weighted_identities h hμ) i).2.1.trans (langlands_T_sequence_bounds.q_p_chain_of_inequalities (holds_sequence_construction_and_weighted_identities h hμ) i).2.2.1).trans
      (n_le_S_plus_one_plus_n (holds_sequence_construction_and_weighted_identities h hμ) (hS μ))
  · exact from_bounded_monotone (fun e al build_lattice_element ω => langlands_T_sequence_bounds.combined_left_adjustment e al build_lattice_element ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_component_error_bound_vanishing_sequences_6 hA hP hW i) (fun i μ hμ => upper_bound_error_bound_vanishing_sequences_3 (holds_sequence_construction_and_weighted_identities h hμ) (hS μ) i)
      (fun i μ hμ => eq_shift_langlands_T_sequence_identities_3 (holds_sequence_construction_and_weighted_identities h hμ) i) (fun i μ hμ hi => (vanishes_beyond_n_error_bound_vanishing_sequences_7 (holds_sequence_construction_and_weighted_identities h hμ) hi).le)
  · exact from_bounded_monotone (fun e al build_lattice_element ω => langlands_T_sequence_bounds.combined_right_adjustment e al build_lattice_element ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_component_error_bound_vanishing_sequences_7 hA hP hW i) (fun i μ hμ => upper_bound_error_bound_vanishing_sequences_4 (holds_sequence_construction_and_weighted_identities h hμ) (hS μ) i)
      (fun i μ hμ => step_bound_error_bound_vanishing_sequences_3 (holds_sequence_construction_and_weighted_identities h hμ) i) (fun i μ hμ hi => (vanishes_beyond_n_error_bound_vanishing_sequences_8 (holds_sequence_construction_and_weighted_identities h hμ) hi).le)

theorem for_shifted_and_truncated (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) :
    decreasing_truncated_sequence_prop n (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n) ∧ decreasing_truncated_sequence_prop n (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) ∧ decreasing_truncated_sequence_prop n (truncated_c_prime t lam e om n) ∧
      decreasing_truncated_sequence_prop (n + 1) (truncated_a_prime t lam e om n) := by
  obtain ⟨hA, hP, hW⟩ := measurability_of_key_functions h
  have hS : ∀ μ i, cast_om_to_real om μ i ≤ S := fun μ i => h.product_bound_approximation_growth_bounds i μ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine from_bounded_monotone (fun e al build_lattice_element ω i => if i < n then langlands_T_sequence_bounds.left_endpoint e al build_lattice_element ω n i - 1 / 2 else 0) t lam e om n
      (S + 1 + n)
      (fun i => Measurable.ite (MeasurableSet.const _) ((measurable_component_error_bound_vanishing_sequences_3 hA hP hW i).sub_const _) measurable_const)
      (fun i μ hμ => minus_half_bound_error_bound_vanishing_sequences_2 (holds_sequence_construction_and_weighted_identities h hμ) (hS μ) i) (fun i μ hμ => minus_half_step_bound_error_bound_vanishing_sequences_2 (holds_sequence_construction_and_weighted_identities h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine from_bounded_monotone (fun e al build_lattice_element ω i => if i < n then langlands_T_sequence_bounds.max_of_equivariance_maps e al build_lattice_element ω n i - 1 / 2 else 0) t lam e om n
      (S + 1 + n)
      (fun i => Measurable.ite (MeasurableSet.const _) ((measurable_component_error_bound_vanishing_sequences_4 hA hP hW i).sub_const _) measurable_const)
      (fun i μ hμ => minus_half_bound_error_bound_vanishing_sequences_3 (holds_sequence_construction_and_weighted_identities h hμ) (hS μ) i) (fun i μ hμ => minus_half_step_bound_error_bound_vanishing_sequences_3 (holds_sequence_construction_and_weighted_identities h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine from_bounded_monotone (fun e al build_lattice_element ω i => if i < n then langlands_T_sequence_bounds.c' e al build_lattice_element ω n i else 0) t lam e om n
      (S + 1 + n) (fun i => Measurable.ite (MeasurableSet.const _) (measurable_c_prime_component hA hP hW i) measurable_const)
      (fun i μ hμ => c_le_bound (holds_sequence_construction_and_weighted_identities h hμ) (hS μ) i) (fun i μ hμ => c_prime_step_bound (holds_sequence_construction_and_weighted_identities h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine from_bounded_monotone (fun e al build_lattice_element ω i => if i ≤ n then langlands_T_sequence_bounds.a' e al build_lattice_element ω n i else 0) t lam e om (n + 1)
      (S + 1 + n) (fun i => Measurable.ite (MeasurableSet.const _) (measurable_a_prime_component hA hP hW i) measurable_const)
      (fun i μ hμ => a_prime_bound (holds_sequence_construction_and_weighted_identities h hμ) (hS μ) i) (fun i μ hμ => a_prime_shift_bound (holds_sequence_construction_and_weighted_identities h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i ≤ n by omega), le_refl]

theorem for_composite_functions (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) :
    decreasing_truncated_sequence_prop n (additive_combinatorics_sieve.scaled_error_bound_gamma (adjusted_difference t lam) e om) ∧ decreasing_truncated_sequence_prop n (additive_combinatorics_sieve.error_bound_no_gamma e om) := by
  obtain ⟨hA, hP, hW⟩ := measurability_of_key_functions h
  have he := h.chain_edge_lengths_positive
  have hn : i₀ + 3 ≤ n := index_bound_from_hypothesis (holds_sequence_construction_and_weighted_identities h one_pos)
  have hanti : ∀ μ, Antitone (cast_om_to_real om μ) := fun μ =>
    antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.iterative_join.2.2.1 i μ)
  have hz : ∀ μ i, i₀ ≤ i → cast_om_to_real om μ i = 0 := fun μ i hi => by simp [cast_om_to_real, h.iterative_join.2.2.2 i hi]
  have hS : ∀ μ i, cast_om_to_real om μ i ≤ S := fun μ i => h.product_bound_approximation_growth_bounds i μ
  refine ⟨⟨fun i => (measurable_component_error_bound_vanishing_sequences_5 hA hP hW i).real_toNNReal, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_,
    fun i hi => ?_⟩, ⟨fun i => ?_, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩⟩
  · exact Real.toNNReal_le_toNNReal (gamma_e_bound_le_C_plus_one _ (at_most_one_sequence_construction_and_weighted_identities h μ) he (hS μ) (om 0 μ).2 i)
  · exact Real.toNNReal_le_toNNReal (antitone_error_bound_vanishing_sequences_2 _ (hanti μ) i)
  · funext μ
    simp only [additive_combinatorics_sieve.scaled_error_bound_gamma, Pi.zero_apply]
    rw [vanishes_beyond_n_error_bound_vanishing_sequences_3 (w := fun j => (om j μ : ℝ)) _ he (hz μ) hn hi, Real.toNNReal_zero]
  · unfold additive_combinatorics_sieve.error_bound_no_gamma iterate_step_gap_bounds.error_bound_no_gamma
    exact ((((hW i).add (hW (i + 1))).div_const 2).sub_const e).max measurable_const |>.real_toNNReal
  · exact Real.toNNReal_le_toNNReal (e_bound_le_C_plus_one he (hS μ) (om 0 μ).2 i)
  · exact Real.toNNReal_le_toNNReal (antitone_error_bound_vanishing_sequences_3 (hanti μ) i)
  · funext μ
    simp only [additive_combinatorics_sieve.error_bound_no_gamma, Pi.zero_apply]
    rw [vanishes_beyond_n_error_bound_vanishing_sequences_4 (w := fun j => (om j μ : ℝ)) he (hz μ) hn hi, Real.toNNReal_zero]

theorem pairwise_reduction_identity (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) (μ : ℝ) :
    (additive_combinatorics_sieve.scaled_error_bound_gamma (adjusted_difference t lam) e om i μ : ℝ) = langlands_T_sequence_bounds.left_gap_positive_part_langlands_T_sequence_bounds e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) i ∧
      (additive_combinatorics_sieve.error_bound_no_gamma e om i μ : ℝ) = langlands_T_sequence_bounds.right_gap_positive_part_langlands_T_sequence_bounds e (cast_om_to_real om μ) i := by
  exact ⟨Real.coe_toNNReal _ (le_max_right _ _), Real.coe_toNNReal _ (le_max_right _ _)⟩

theorem uniform_bound_by_S_plus_n_plus_two (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    (pS t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (q_sequence t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (w_sequence t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (sequence_x t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (truncated_a_prime t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (truncated_c_prime t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (additive_combinatorics_sieve.scaled_error_bound_gamma (adjusted_difference t lam) e om i μ : ℝ) ≤ S + n + 2 ∧ (additive_combinatorics_sieve.error_bound_no_gamma e om i μ : ℝ) ≤ S + n + 2 := by
  have hS : ∀ i, cast_om_to_real om μ i ≤ S := fun i => h.product_bound_approximation_growth_bounds i μ
  have hw0 : 0 ≤ cast_om_to_real om μ 0 := (om 0 μ).2
  have hS0 : 0 ≤ S := hw0.trans (hS 0)
  have hB0 : (0 : ℝ) ≤ S + n + 2 := by positivity
  have h_lin_form_bound : ∀ x : ℝ, x ≤ S + 1 + n → x ≤ S + n + 2 := fun x hx => by linarith
  refine ⟨upper_bound_sequence_construction_and_weighted_identities (fun e al build_lattice_element ω => langlands_T_sequence_bounds.p e al build_lattice_element ω n) t lam e om i μ _ hB0 fun hμ => h_lin_form_bound _
      ((langlands_T_sequence_bounds.q_p_chain_of_inequalities (holds_sequence_construction_and_weighted_identities h hμ) i).2.2.1.trans (n_le_S_plus_one_plus_n (holds_sequence_construction_and_weighted_identities h hμ) hS)),
    upper_bound_sequence_construction_and_weighted_identities (fun e al build_lattice_element ω => langlands_T_sequence_bounds.q e al build_lattice_element ω n) t lam e om i μ _ hB0 fun hμ => h_lin_form_bound _
      (((langlands_T_sequence_bounds.q_p_chain_of_inequalities (holds_sequence_construction_and_weighted_identities h hμ) i).2.1.trans (langlands_T_sequence_bounds.q_p_chain_of_inequalities (holds_sequence_construction_and_weighted_identities h hμ) i).2.2.1).trans
        (n_le_S_plus_one_plus_n (holds_sequence_construction_and_weighted_identities h hμ) hS)),
    upper_bound_sequence_construction_and_weighted_identities (fun e al build_lattice_element ω => langlands_T_sequence_bounds.combined_left_adjustment e al build_lattice_element ω n) t lam e om i μ _ hB0 fun hμ => h_lin_form_bound _
      (upper_bound_error_bound_vanishing_sequences_3 (holds_sequence_construction_and_weighted_identities h hμ) hS i),
    upper_bound_sequence_construction_and_weighted_identities (fun e al build_lattice_element ω => langlands_T_sequence_bounds.combined_right_adjustment e al build_lattice_element ω n) t lam e om i μ _ hB0 fun hμ => h_lin_form_bound _
      (upper_bound_error_bound_vanishing_sequences_4 (holds_sequence_construction_and_weighted_identities h hμ) hS i),
    upper_bound_sequence_construction_and_weighted_identities (fun e al build_lattice_element ω i => if i < n then langlands_T_sequence_bounds.left_endpoint e al build_lattice_element ω n i - 1 / 2 else 0) t lam e om i μ _ hB0
      fun hμ => h_lin_form_bound _ (minus_half_bound_error_bound_vanishing_sequences_2 (holds_sequence_construction_and_weighted_identities h hμ) hS i),
    upper_bound_sequence_construction_and_weighted_identities (fun e al build_lattice_element ω i => if i < n then langlands_T_sequence_bounds.max_of_equivariance_maps e al build_lattice_element ω n i - 1 / 2 else 0) t lam e om i μ _ hB0
      fun hμ => h_lin_form_bound _ (minus_half_bound_error_bound_vanishing_sequences_3 (holds_sequence_construction_and_weighted_identities h hμ) hS i),
    upper_bound_sequence_construction_and_weighted_identities (fun e al build_lattice_element ω i => if i ≤ n then langlands_T_sequence_bounds.a' e al build_lattice_element ω n i else 0) t lam e om i μ _ hB0
      fun hμ => h_lin_form_bound _ (a_prime_bound (holds_sequence_construction_and_weighted_identities h hμ) hS i),
    upper_bound_sequence_construction_and_weighted_identities (fun e al build_lattice_element ω i => if i < n then langlands_T_sequence_bounds.c' e al build_lattice_element ω n i else 0) t lam e om i μ _ hB0
      fun hμ => h_lin_form_bound _ (c_le_bound (holds_sequence_construction_and_weighted_identities h hμ) hS i), ?_, ?_⟩
  · rw [(pairwise_reduction_identity t lam e om i μ).1]
    have h1 : langlands_T_sequence_bounds.left_gap_positive_part_langlands_T_sequence_bounds e (complement_weight t μ) (build_lattice_element lam μ) (cast_om_to_real om μ) i ≤ S + 1 :=
      gamma_e_bound_le_C_plus_one _ (at_most_one_sequence_construction_and_weighted_identities h μ) h.chain_edge_lengths_positive hS hw0 i
    linarith
  · rw [(pairwise_reduction_identity t lam e om i μ).2]
    have h1 : langlands_T_sequence_bounds.right_gap_positive_part_langlands_T_sequence_bounds e (cast_om_to_real om μ) i ≤ S + 1 := e_bound_le_C_plus_one h.chain_edge_lengths_positive hS hw0 i
    linarith

end additive_combinatorics_sieve.sequence_construction_and_weighted_identities
