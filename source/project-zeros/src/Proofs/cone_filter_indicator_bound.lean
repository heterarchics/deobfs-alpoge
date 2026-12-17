module

public import Proofs.zmod_tuple_bijections

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_cone_indicator_parameters

open additive_combinatorics_sieve

def filter_params (β T : ℝ) (hβ : 0 < β) (hT : 100 ≤ T) : Parameters where
  β := β
  η := Real.log (2 * (1 - 2 / T)) / ⌊T⌋₊
  K := ⌊T⌋₊
  beta_pos_x := hβ
  h_eta_pos_4 := by
    have valuation_subring_integral : 0 < T := by linarith
    have hfl : (0 : ℝ) < ⌊T⌋₊ := by
      have : (1 : ℕ) ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
      exact_mod_cast this
    refine div_pos (Real.log_pos ?_) hfl
    have : 2 / T ≤ 1 / 50 := by rw [div_le_iff₀ valuation_subring_integral]; linarith
    linarith
  eta_bound_7 := by
    have valuation_subring_integral : 0 < T := by linarith
    have hfl : (100 : ℝ) ≤ ⌊T⌋₊ := by
      have : (100 : ℕ) ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
      exact_mod_cast this
    have h4 : 0 ≤ 2 / T := by positivity
    have hx : 0 < 2 * (1 - 2 / T) := by
      have : 2 / T ≤ 1 / 50 := by rw [div_le_iff₀ valuation_subring_integral]; linarith
      linarith
    have hl := Real.log_le_sub_one_of_pos hx
    rw [div_le_iff₀ (by linarith)]
    linarith

theorem exp_K_eta_equals_target (β T : ℝ) (hβ : 0 < β) (hT : 100 ≤ T) :
    Real.exp ((filter_params β T hβ hT).K * (filter_params β T hβ hT).η) = 2 * (1 - 2 / T) := by
  have valuation_subring_integral : 0 < T := by linarith
  have hfl : (0 : ℝ) < ⌊T⌋₊ := by
    have : (1 : ℕ) ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast this
  have hx : 0 < 2 * (1 - 2 / T) := by
    have : 2 / T ≤ 1 / 50 := by rw [div_le_iff₀ valuation_subring_integral]; linarith
    linarith
  show Real.exp ((⌊T⌋₊ : ℝ) * (Real.log (2 * (1 - 2 / T)) / ⌊T⌋₊)) = _
  rw [mul_div_cancel₀ _ hfl.ne', Real.exp_log hx]

theorem sum_indicators_equals_Ioc_indicator (g : Parameters) (n : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range n, (g.pairing_map j).indicator (1 : ℝ → ℝ≥0) μ =
      (Set.Ioc g.β (g.β * Real.exp (n * g.η))).indicator (fun _ => (1 : ℝ≥0)) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hη := g.h_eta_pos_4
    have hb : g.β ≤ g.β * Real.exp (n * g.η) :=
      le_mul_of_one_le_right g.beta_pos_x.le (Real.one_le_exp (by positivity))
    have hc : g.β * Real.exp (n * g.η) ≤ g.β * Real.exp (((n : ℝ) + 1) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hη.le))
        g.beta_pos_x.le
    have hd : Disjoint (Set.Ioc g.β (g.β * Real.exp (n * g.η)))
        (Set.Ioc (g.β * Real.exp (n * g.η)) (g.β * Real.exp (((n : ℝ) + 1) * g.η))) :=
      Set.Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
    push_cast
    rw [← Set.Ioc_union_Ioc_eq_Ioc hb hc, Set.indicator_union_of_disjoint hd]
    rfl

theorem sum_K_indicators_equals_Ioc_indicator (g : Parameters) :
    (fun μ => ∑ j ∈ Finset.range g.K, (g.pairing_map j).indicator (1 : ℝ → ℝ≥0) μ) =
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun _ => (1 : ℝ≥0) :=
  funext fun μ => sum_indicators_equals_Ioc_indicator g g.K μ

theorem cone_truncation_of_Ioc_indicator_satisfies_decreasing_property (n : ℕ) (a b : ℝ) :
    decreasing_truncated_sequence_prop n (additive_combinatorics_sieve.Cone.truncate_at_j n ((Set.Ioc a b).indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [additive_combinatorics_sieve.Cone.truncate_at_j]
    split_ifs
    · exact measurable_const.indicator measurableSet_Ioc
    · exact measurable_const
  · simp only [additive_combinatorics_sieve.Cone.truncate_at_j]
    split_ifs
    · by_cases h : μ ∈ Set.Ioc a b <;> simp [Set.indicator, h]
    · simp
  · simp only [additive_combinatorics_sieve.Cone.truncate_at_j]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le _ | (exfalso; omega) | simp
  · simp only [additive_combinatorics_sieve.Cone.truncate_at_j]
    rw [if_neg (by omega)]

theorem cone_indicator_measure_bounded (n : ℕ) (a b : ℝ) (m : ℕ) (μ : ℝ) :
    additive_combinatorics_sieve.Cone.truncate_at_j n ((Set.Ioc a b).indicator fun _ => (1 : ℝ≥0)) m μ ≤ 1 := by
  simp only [additive_combinatorics_sieve.Cone.truncate_at_j]
  split_ifs
  · by_cases h : μ ∈ Set.Ioc a b <;> simp [Set.indicator, h]
  · simp

theorem filter_property_of_cone_indicator (g : Parameters) (n : ℕ) :
    g.consistent_weighting (additive_combinatorics_sieve.Cone.truncate_at_j n ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun _ => (1 : ℝ≥0))) := by
  have hη := g.h_eta_pos_4
  have key : ∀ i < g.K, ∀ ν ∈ g.pairing_map i,
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ => (1 : ℝ≥0)) ν = 1 := by
    intro i hi ν hν
    simp only [Parameters.pairing_map, Set.mem_Ioc] at hν
    apply Set.indicator_of_mem
    have h_dim_extension : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
    constructor
    · exact lt_of_le_of_lt (le_mul_of_one_le_right g.beta_pos_x.le (Real.one_le_exp (by positivity))) hν.1
    · exact hν.2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_dim_extension hη.le)) g.beta_pos_x.le)
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [additive_combinatorics_sieve.Cone.truncate_at_j]
    split_ifs
    · rw [key i hi μ hμ, key i hi μ' hμ']
    · rfl
  · simp only [additive_combinatorics_sieve.Cone.truncate_at_j]
    split_ifs
    · rw [← sum_indicators_equals_Ioc_indicator g g.K μ]
      exact Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hμ i (Finset.mem_range.mp hi)) _
    · rfl

end spectral_character_approximation.Filter.filter_cone_indicator_parameters
