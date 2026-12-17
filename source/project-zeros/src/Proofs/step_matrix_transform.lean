module
public import Proofs.gauss_sum_modulus_scaling
public import Proofs.sieve_weighted_indicator

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure spectral_character_approximation.normalization_structure spectral_character_approximation.sieve_construction_estimates

variable {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50) (kl uniform_zero_bound : ℕ)

private theorem membership_in_partition_set_partition_index_properties {i : ℕ} {μ : ℝ} :
    μ ∈ (make_decay_params h η hh hη eta_bound kl uniform_zero_bound).pairing_map i ↔ 0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 + kl = i := by
  have e1 : h * Real.exp (-(kl * η)) * Real.exp (i * η) = h * Real.exp (((i : ℝ) - kl) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : h * Real.exp (-(kl * η)) * Real.exp ((i + 1) * η) = h * Real.exp (((i : ℝ) - kl + 1) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [Parameters.pairing_map, make_decay_params, Set.mem_Ioc, e1, e2]
  constructor
  · rintro ⟨h1, h2⟩
    have hμ : 0 < μ := lt_trans (by positivity) h1
    refine ⟨hμ, ?_⟩
    have hq : 0 < μ / h := div_pos hμ hh
    have l1 : ((i : ℝ) - kl) * η < Real.log (μ / h) := by
      rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hh]
      linarith
    have choice_q_H_pi_bound : Real.log (μ / h) ≤ ((i : ℝ) - kl + 1) * η := by
      rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hh]
      linarith
    have hc : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) - kl + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor
      · rw [lt_div_iff₀ hη]
        linarith
      · rw [div_le_iff₀ hη]
        linarith
    omega
  · rintro ⟨hμ, hc⟩
    have hc' : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) - kl + 1 := by omega
    rw [Int.ceil_eq_iff] at hc'
    push_cast at hc'
    obtain ⟨c1, c2⟩ := hc'
    rw [lt_div_iff₀ hη] at c1
    rw [div_le_iff₀ hη] at c2
    have hq : 0 < μ / h := div_pos hμ hh
    have l1 := (Real.lt_log_iff_exp_lt hq).1 (by linarith : ((i : ℝ) - kl) * η < Real.log (μ / h))
    have choice_q_H_pi_bound := (Real.log_le_iff_le_exp hq).1 (by linarith : Real.log (μ / h) ≤ ((i : ℝ) - kl + 1) * η)
    rw [lt_div_iff₀ hh] at l1
    rw [div_le_iff₀ hh] at choice_q_H_pi_bound
    constructor <;> linarith

private theorem sum_zero_when_disjoint (S : Finset ℕ) (F : ℕ → ℝ≥0) {μ : ℝ}
    (h0 : ∀ i ∈ S, μ ∉ (make_decay_params h η hh hη eta_bound kl uniform_zero_bound).pairing_map i) :
    ∑ i ∈ S, F i * ((make_decay_params h η hh hη eta_bound kl uniform_zero_bound).pairing_map i).indicator 1 μ = 0 := by
  classical
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Set.indicator_apply, if_neg (h0 i hi), mul_zero]

private theorem sum_evaluates_at_matching_index (S : Finset ℕ) (F : ℕ → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) (n : ℕ)
    (hn : ⌈Real.log (μ / h) / η⌉ - 1 + kl = n) :
    ∑ i ∈ S, F i * ((make_decay_params h η hh hη eta_bound kl uniform_zero_bound).pairing_map i).indicator 1 μ = if n ∈ S then F n else 0 := by
  classical
  by_cases hnS : n ∈ S
  · rw [if_pos hnS, Finset.sum_eq_single n]
    · rw [Set.indicator_apply, if_pos ((membership_in_partition_set_partition_index_properties hh hη eta_bound kl uniform_zero_bound).2 ⟨hμ, hn⟩), Pi.one_apply, mul_one]
    · intro i _ opaque_X_property_from_group_data
      rw [Set.indicator_apply, if_neg, mul_zero]
      intro hm
      have := ((membership_in_partition_set_partition_index_properties hh hη eta_bound kl uniform_zero_bound).1 hm).2
      exact opaque_X_property_from_group_data (by omega)
    · intro h
      exact absurd hnS h
  · rw [if_neg hnS]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Set.indicator_apply, if_neg, mul_zero]
    intro hm
    have := ((membership_in_partition_set_partition_index_properties hh hη eta_bound kl uniform_zero_bound).1 hm).2
    have opaque_X_property_from_group_data : i = n := by omega
    exact hnS (opaque_X_property_from_group_data ▸ hi)

def step_indicator_matrix (f : ℕ → ℕ) : grid_function_type := fun j k =>
  if 0 ≤ k + kl ∧ k + kl < kl + uniform_zero_bound ∧ j < f (k + kl).toNat then 1 else 0

def weighted_membership_matrix (U : Finset ℕ) (r l : ℕ) : grid_function_type := fun j k =>
  if 0 ≤ k + kl ∧ k + kl < kl + uniform_zero_bound ∧ (k + kl).toNat ∈ U then ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) else 0

def mixed_block_matrix (m i : ℕ) : grid_function_type := fun j k =>
  if 0 ≤ k ∧ k < uniform_zero_bound then ((m - i - j : ℕ) : ℝ≥0) / (5 * m : ℝ≥0)
  else if -(kl : ℤ) ≤ k ∧ k < 0 then (if j < m then 1 else 0) else 0

theorem step_matrix_transform_identity (f : ℕ → ℕ) :
    weighted_indicator_sum_sieve_approximation_2 (make_decay_params h η hh hη eta_bound kl uniform_zero_bound) f = grid_function_type.iterative_join (step_indicator_matrix kl uniform_zero_bound f) h η := by
  funext j μ
  have hF : ∀ i, (if j < f i then ((make_decay_params h η hh hη eta_bound kl uniform_zero_bound).pairing_map i).indicator 1 μ else 0 : ℝ≥0) =
      (if j < f i then 1 else 0) * ((make_decay_params h η hh hη eta_bound kl uniform_zero_bound).pairing_map i).indicator 1 μ := by
    intro i
    split_ifs <;> simp
  have hK : (make_decay_params h η hh hη eta_bound kl uniform_zero_bound).K = kl + uniform_zero_bound := rfl
  simp only [weighted_indicator_sum_sieve_approximation_2, grid_function_type.iterative_join, step_indicator_matrix]
  rw [Finset.sum_congr rfl fun i _ => hF i, hK]
  by_cases hμ : 0 < μ
  · rw [if_pos hμ]
    rcases lt_or_ge (⌈Real.log (μ / h) / η⌉ - 1 + kl) 0 with hz | hz
    · rw [sum_zero_when_disjoint hh hη eta_bound kl uniform_zero_bound _ _ fun i _ hm => by
        have := ((membership_in_partition_set_partition_index_properties hh hη eta_bound kl uniform_zero_bound).1 hm).2
        omega]
      rw [if_neg (by omega)]
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
      rw [sum_evaluates_at_matching_index hh hη eta_bound kl uniform_zero_bound _ _ hμ n hn, hn]
      simp only [Finset.mem_range, Int.toNat_natCast]
      by_cases h1 : n < kl + uniform_zero_bound
      · rw [if_pos h1]
        by_cases h2 : j < f n
        · rw [if_pos h2, if_pos ⟨by omega, by omega, h2⟩]
        · rw [if_neg h2, if_neg fun h => h2 h.2.2]
      · rw [if_neg h1, if_neg fun h => h1 (by omega)]
  · rw [if_neg hμ]
    exact sum_zero_when_disjoint hh hη eta_bound kl uniform_zero_bound _ _ fun i _ hm => hμ ((membership_in_partition_set_partition_index_properties hh hη eta_bound kl uniform_zero_bound).1 hm).1

theorem weighted_matrix_transform_identity (U : Finset ℕ) (r l : ℕ) :
    weighted_indicator_sum_sieve_approximation_3 (make_decay_params h η hh hη eta_bound kl uniform_zero_bound) U r l = grid_function_type.iterative_join (weighted_membership_matrix kl uniform_zero_bound U r l) h η := by
  funext j μ
  have hK : (make_decay_params h η hh hη eta_bound kl uniform_zero_bound).K = kl + uniform_zero_bound := rfl
  have hF : ∀ i, (((r - (l + j) : ℕ) : ℝ≥0) / ((r : ℝ≥0) * ((make_decay_params h η hh hη eta_bound kl uniform_zero_bound).pairing_map i).indicator 1 μ) :
      ℝ≥0) = ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) * ((make_decay_params h η hh hη eta_bound kl uniform_zero_bound).pairing_map i).indicator 1 μ := by
    intro i
    classical
    rw [Set.indicator_apply]
    split_ifs <;> simp
  simp only [weighted_indicator_sum_sieve_approximation_3, grid_function_type.iterative_join, weighted_membership_matrix, smul_eq_mul, hK]
  rw [Finset.sum_congr rfl fun i _ => hF i]
  by_cases hμ : 0 < μ
  · rw [if_pos hμ]
    rcases lt_or_ge (⌈Real.log (μ / h) / η⌉ - 1 + kl) 0 with hz | hz
    · rw [sum_zero_when_disjoint hh hη eta_bound kl uniform_zero_bound _ _ fun i _ hm => by
        have := ((membership_in_partition_set_partition_index_properties hh hη eta_bound kl uniform_zero_bound).1 hm).2
        omega]
      rw [if_neg (by omega)]
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
      rw [sum_evaluates_at_matching_index hh hη eta_bound kl uniform_zero_bound _ (fun _ => ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0)) hμ n hn, hn]
      simp only [Finset.mem_filter, Int.toNat_natCast]
      by_cases h1 : n ∈ U ∧ n < kl + uniform_zero_bound
      · rw [if_pos h1, if_pos ⟨by omega, by omega, h1.1⟩]
      · rw [if_neg h1, if_neg fun h => h1 ⟨h.2.2, by omega⟩]
  · rw [if_neg hμ]
    exact sum_zero_when_disjoint hh hη eta_bound kl uniform_zero_bound _ _ fun i _ hm => hμ ((membership_in_partition_set_partition_index_properties hh hη eta_bound kl uniform_zero_bound).1 hm).1

theorem block_matrix_transform_identity {κ m : ℕ} (α : is_norm_on_R2 κ m) :
    weighted_sum_indicator_sieve_approximation_main_theorems (make_decay_params h η hh hη eta_bound kl uniform_zero_bound) kl kl uniform_zero_bound α = grid_function_type.iterative_join (mixed_block_matrix kl uniform_zero_bound m α.2) h η := by
  funext j μ
  simp only [weighted_sum_indicator_sieve_approximation_main_theorems, grid_function_type.iterative_join, mixed_block_matrix, Nat.sub_self]
  by_cases hμ : 0 < μ
  · rw [if_pos hμ]
    rcases lt_or_ge (⌈Real.log (μ / h) / η⌉ - 1 + kl) 0 with hz | hz
    · rw [sum_zero_when_disjoint hh hη eta_bound kl uniform_zero_bound _ _ fun i _ hm => by
        have := ((membership_in_partition_set_partition_index_properties hh hη eta_bound kl uniform_zero_bound).1 hm).2
        omega]
      rw [if_neg (by omega), if_neg (by omega)]
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
      rw [sum_evaluates_at_matching_index hh hη eta_bound kl uniform_zero_bound _ _ hμ n hn]
      generalize ⌈Real.log (μ / h) / η⌉ - 1 = c at hn ⊢
      simp only [Finset.mem_Ico]
      split_ifs <;> first | rfl | (exfalso; omega)
  · rw [if_neg hμ]
    exact sum_zero_when_disjoint hh hη eta_bound kl uniform_zero_bound _ _ fun i _ hm => hμ ((membership_in_partition_set_partition_index_properties hh hη eta_bound kl uniform_zero_bound).1 hm).1

theorem weight_ratio_identity {r : ℕ} (hr : 1 ≤ r) (l j : ℕ) (k : ℤ) :
    ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) = linear_decay_profile r l j k := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  simp only [linear_decay_profile]
  rw [← NNReal.coe_inj, NNReal.coe_div, Real.coe_toNNReal', NNReal.coe_natCast, NNReal.coe_natCast]
  rcases le_or_gt (l + j) r with h | h
  · rw [Nat.cast_sub h, max_eq_left]
    · push_cast
      rw [sub_div, div_self hr'.ne']
    · rw [sub_nonneg, div_le_one hr']
      exact_mod_cast h
  · rw [show r - (l + j) = 0 by omega, Nat.cast_zero, zero_div, max_eq_right]
    rw [sub_nonpos, le_div_iff₀ hr', one_mul]
    exact_mod_cast h.le

theorem base_kl_coefficient_identity {m : ℕ} (hm : 1 ≤ m) (h_coeff_integrality : uniform_zero_bound = ⌈Real.log 2 / η⌉₊) (i j : ℕ) (k : ℤ) :
    (0 ≤ k → k < uniform_zero_bound → mixed_block_matrix kl uniform_zero_bound m i j k = linear_decay_profile m i j k / 5) ∧
      min 1 (5 * mixed_block_matrix kl uniform_zero_bound m i j k) = op_a m η (-(kl : ℤ)) i j k := by
  have log_height_division_bound : ((m - i - j : ℕ) : ℝ≥0) / (5 * m : ℝ≥0) = linear_decay_profile m i j k / 5 := by
    rw [← weight_ratio_identity hm i j k, Nat.sub_sub, div_div, mul_comm (5 : ℝ≥0)]
  have hK : (0 ≤ k ∧ k < (uniform_zero_bound : ℤ)) ↔ (0 ≤ k ∧ k < ⌈Real.log 2 / η⌉) := by
    constructor
    · rintro ⟨h0, h1⟩
      lift k to ℕ using h0
      refine ⟨by omega, ?_⟩
      rw [Int.lt_ceil]
      have : k < ⌈Real.log 2 / η⌉₊ := by rw [← h_coeff_integrality]; exact_mod_cast h1
      exact_mod_cast Nat.lt_ceil.1 this
    · rintro ⟨h0, h1⟩
      lift k to ℕ using h0
      refine ⟨by omega, ?_⟩
      rw [Int.lt_ceil] at h1
      have : k < ⌈Real.log 2 / η⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h1)
      rw [← h_coeff_integrality] at this
      exact_mod_cast this
  have hom : linear_decay_profile m i j k ≤ 1 := by
    simp only [linear_decay_profile]
    rw [Real.toNNReal_le_one]
    have : 0 ≤ ((i : ℝ) + j) / m := by positivity
    linarith
  refine ⟨fun h0 h1 => ?_, ?_⟩
  · simp only [mixed_block_matrix]
    rw [if_pos ⟨h0, h1⟩, log_height_division_bound]
  · simp only [mixed_block_matrix, op_a]
    by_cases hA : 0 ≤ k ∧ k < (uniform_zero_bound : ℤ)
    · rw [if_pos hA, if_pos (hK.1 hA), log_height_division_bound, mul_div_cancel₀ _ (by norm_num : (5 : ℝ≥0) ≠ 0)]
      exact min_eq_right hom
    · rw [if_neg hA, if_neg fun h => hA (hK.2 h)]
      split_ifs <;> simp

end spectral_character_approximation.Base
