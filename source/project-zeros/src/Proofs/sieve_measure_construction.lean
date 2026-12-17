module

public import Proofs.weighted_sum_construction_3
public import Proofs.complexity_bound_proof
public import Proofs.additive_combinatorics_sieve_11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.sieve_measure_construction
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure

theorem disjoint_intervals (g : Parameters) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.pairing_map i) (g.pairing_map j) := by
  have key : ∀ {a b : ℕ}, a < b → Disjoint (g.pairing_map a) (g.pairing_map b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro μ ha hb
    have h1 : μ ≤ g.β * Real.exp ((a + 1) * g.η) := ha.2
    have h2 : g.β * Real.exp (b * g.η) < μ := hb.1
    have h3 : ((a : ℝ) + 1) * g.η ≤ b * g.η := by
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.h_eta_pos_4.le
    have h4 : g.β * Real.exp ((a + 1) * g.η) ≤ g.β * Real.exp (b * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) g.beta_pos_x.le
    linarith
  rcases lt_or_gt_of_ne hij with h | h
  · exact key h
  · exact (key h).symm

theorem measure_bounded_by_n (g : Parameters) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) (μ : ℝ) : weighted_sum_over_partition g f μ ≤ n := by
  classical
  unfold weighted_sum_over_partition
  by_cases h : ∃ i ∈ Finset.range g.K, μ ∈ g.pairing_map i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi fun j _ hji => if_neg fun log_height_bound_2 =>
      Set.disjoint_left.1 (disjoint_intervals g hji) log_height_bound_2 hμ]
    rw [if_pos hμ]
    exact hf i
  · push_neg at h
    rw [Finset.sum_eq_zero fun i hi => if_neg (h i hi)]
    exact Nat.zero_le n

theorem measure_is_measurable (g : Parameters) (f : ℕ → ℕ) : Measurable (weighted_sum_over_partition g f) := by
  unfold weighted_sum_over_partition
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (by exact measurableSet_Ioc) measurable_const measurable_const

theorem measure_vanishes_outside_union (g : Parameters) {f : ℕ → ℕ} {U : Set ℝ} (ht : ∀ i, f i ≠ 0 → g.pairing_map i ⊆ U) {μ : ℝ}
    (hμ : μ ∉ U) : weighted_sum_over_partition g f μ = 0 := by
  classical
  unfold weighted_sum_over_partition
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h_is_integral_8 : μ ∈ g.pairing_map i
  · rw [if_pos h_is_integral_8]
    by_contra hfi
    exact hμ (ht i hfi h_is_integral_8)
  · exact if_neg h_is_integral_8

theorem exponential_point_in_interval (g : Parameters) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.pairing_map i := by
  refine ⟨?_, le_rfl⟩
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) g.beta_pos_x
  nlinarith [g.h_eta_pos_4]

theorem main_sieve_construction_sieve_measure_construction (h_lex_group_def : additive_combinatorics_sieve.prime_interval_and_condition_prop) {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} (hc : 2 ≤ c) (hW : integral_section_main c sc g sc.T)
    {Θ : ℝ} {r : ℕ}
    (r_le_theta : (r : ℝ) ≤ Θ) (h_scaled_bound_le_threshold : Θ ≤ sc.T) (h_sep : sc.n * Real.log sc.Y ≤ Θ) {ϖ : ℝ≥0} {i₀ : ℕ}
    (hK : i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K) (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)))
    {f : ℕ → ℕ} (hf : ∀ i, f i ≤ sc.n)
    (ht : ∀ i, f i ≠ 0 → i < g.K ∧ g.pairing_map i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) :
    (sc.n : ℝ) ≤ Θ ∧ 0 < ϖ ∧ ∀ P ∈ sc.ω.S, r < (P : ℕ) ∧ truncation_cone_approximation.bounded_support_function P sc.n ϖ (weighted_sum_over_partition g f) ∧
      ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + ⌈Real.log 2 / g.η⌉₊ := by
  obtain ⟨_, h_log_bound_96, beta_in_t, hlo, _, term_vhdacr, volume_real_thin_eq, _⟩ := hW
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have beta_ne_zero := g.beta_pos_x
  have h_cc_nonzero := g.h_eta_pos_4
  have iterated_tower_bounds_2 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx hc
  have hβ : sc.T ^ 2 ≤ g.β := iterated_tower_bounds_2.trans beta_in_t
  have cumulative_implication : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := by linarith
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have h_beta_sq_le_lo : (g.β * sc.T) ^ 2 ≤ sc.lo := (pow_le_pow_right₀ h_product_ge_one hc).trans hlo
  have hx : (10000 : ℝ) ≤ g.β * sc.T := by
    have : g.β ≤ g.β * sc.T := le_mul_of_one_le_right beta_ne_zero.le analytic_approx
    linarith
  have hxx : g.β * sc.T ≤ (g.β * sc.T) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right (by linarith) h_product_ge_one
  have eval_nonzero : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) one_le_exp_beta
  have h_lo_le_p : ∀ P ∈ sc.ω.S, sc.lo < ((P : ℕ) : ℝ) := by
    intro P hP
    have h1 : ⌊sc.lo⌋₊ < (P : ℕ) := (volume_real_thin_eq P hP).1
    have h2 : ((⌊sc.lo⌋₊ : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast h1
    rwa [← term_vhdacr] at h2
  have hS : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := hS
  have hY : sc.lo < sc.Y := (h_lo_le_p P₀ hP₀).trans_le (sc.scaled_component_has P₀ hP₀).2
  have h_log_y_eq : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hn : (sc.n : ℝ) ≤ Θ := by
    have h0 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left h_log_y_eq h0
    linarith
  have h_exp_nilpotent : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have h_varpi_ne_zero : (0 : ℝ) < ϖ := by rw [hϖ]; positivity
  have h_archimedean_val : i₀ ≤ g.K := le_trans (Nat.le_add_right _ _) hK
  have exp_le_bound : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.2 ?_) h_log_bound_96
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_archimedean_val) h_cc_nonzero.le
  have h_pow_bound_20 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + ⌈Real.log 2 / g.η⌉₊ := by
    intro i hfi
    have hmem := (ht i hfi).2 (exponential_point_in_interval g i)
    rw [hϖ] at hmem
    obtain ⟨ideal_restriction_norm_bound, bound_monotone_exponent⟩ := hmem
    have hsplit : Real.exp ((i + 1) * g.η) = Real.exp (((i : ℝ) + 1 - i₀) * g.η) * Real.exp (i₀ * g.η) := by
      rw [← Real.exp_add]
      ring_nf
    have h_e_eq_zero : 0 < Real.exp (i₀ * g.η) := Real.exp_pos _
    have h_sup_le_sup : 0 < g.β * Real.exp (i₀ * g.η) := mul_pos beta_ne_zero h_e_eq_zero
    constructor
    · by_contra hlt
      push_neg at hlt
      have h1 : ((i : ℝ) + 1 - i₀) * g.η ≤ 0 := by
        have : (i : ℝ) + 1 ≤ i₀ := by exact_mod_cast hlt
        nlinarith
      have h2 : Real.exp (((i : ℝ) + 1 - i₀) * g.η) ≤ 1 := Real.exp_le_one_iff.2 h1
      rw [hsplit] at ideal_restriction_norm_bound
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h_e_eq_zero.le) beta_ne_zero.le
      linarith
    · rw [hsplit] at bound_monotone_exponent
      have h1 : Real.exp (((i : ℝ) + 1 - i₀) * g.η) < 2 := by
        by_contra independent_on_Z
        push_neg at independent_on_Z
        have := mul_le_mul_of_nonneg_right independent_on_Z h_sup_le_sup.le
        linarith
      have h2 : ((i : ℝ) + 1 - i₀) * g.η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 h1
      have h3 : (i : ℝ) + 1 - i₀ < Real.log 2 / g.η := (lt_div_iff₀ h_cc_nonzero).2 h2
      have h4 : (i : ℝ) + 1 < i₀ + (⌈Real.log 2 / g.η⌉₊ : ℕ) := by
        have := Nat.le_ceil (Real.log 2 / g.η)
        linarith
      have h5 : i + 1 < i₀ + ⌈Real.log 2 / g.η⌉₊ := by exact_mod_cast h4
      omega
  have hIoo : ∀ P ∈ sc.ω.S, Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) ⊆ Set.Ioo 1 ((P : ℕ) : ℝ) := by
    intro P hP μ hμ
    rw [hϖ] at hμ
    have hP := h_lo_le_p P hP
    constructor
    · have : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right beta_ne_zero.le h_exp_nilpotent
      linarith [hμ.1]
    · have h1 := mul_le_mul_of_nonneg_left exp_le_bound beta_ne_zero.le
      have h2 : 8 / 5 * (g.β * sc.T) < (g.β * sc.T) ^ 2 := by nlinarith
      linarith [hμ.2]
  refine ⟨hn, h_varpi_ne_zero, fun P hP => ⟨?_, ?_, h_pow_bound_20⟩⟩
  · have h1 : ((r : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by linarith [h_lo_le_p P hP]
    exact_mod_cast h1
  · exact
      { measurable := measure_is_measurable g f
        le := measure_bounded_by_n g hf
        support_outside_range := fun μ hμ => measure_vanishes_outside_union g (fun i hfi => (ht i hfi).2) hμ
        h_support_subset_4 := by
          rw [h_lex_group_def.1 P]
          exact hIoo P hP }

end spectral_character_approximation.normalization_structure.sieve_measure_construction
