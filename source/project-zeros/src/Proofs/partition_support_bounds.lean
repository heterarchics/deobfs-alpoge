module

public import Proofs.step_matrix_transform
public import Proofs.weight_sieve_construction
public import Proofs.step_function_evaluation

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.sieve_support_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.normalization_structure

variable {h η : ℝ}

namespace partition_index_properties

theorem support_function_set (hη : 0 < η) {k : ℤ} (h1 : 1.33 ≤ Real.exp (k * η)) (h2 : Real.exp ((k + 1) * η) ≤ 1.47) :
    0 ≤ k ∧ k < (⌈Real.log 2 / η⌉₊ : ℤ) := by
  constructor
  · by_contra hk
    have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have : k * η ≤ 0 := by nlinarith
    have := Real.exp_le_one_iff.2 this
    norm_num at h1
    linarith
  · have hlt : (k + 1) * η < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith
    have hle : Real.log 2 / η ≤ (⌈Real.log 2 / η⌉₊ : ℝ) := Nat.le_ceil _
    have hk : (k : ℝ) + 1 < Real.log 2 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have : (k : ℝ) < ((⌈Real.log 2 / η⌉₊ : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this

variable (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50) (kl uniform_zero_bound : ℕ)

theorem membership_in_partition_set_partition_index_properties {i : ℕ} {μ : ℝ} :
    μ ∈ (Base.make_decay_params h η hh hη eta_bound kl uniform_zero_bound).pairing_map i ↔ 0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 + kl = i := by
  have e1 : h * Real.exp (-(kl * η)) * Real.exp (i * η) = h * Real.exp (((i : ℝ) - kl) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : h * Real.exp (-(kl * η)) * Real.exp ((i + 1) * η) = h * Real.exp (((i : ℝ) - kl + 1) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [Parameters.pairing_map, Base.make_decay_params, Set.mem_Ioc, e1, e2]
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

theorem sum_zero_when_disjoint (S : Finset ℕ) (F : ℕ → ℝ≥0) {μ : ℝ}
    (h0 : ∀ i ∈ S, μ ∉ (Base.make_decay_params h η hh hη eta_bound kl uniform_zero_bound).pairing_map i) :
    ∑ i ∈ S, F i * ((Base.make_decay_params h η hh hη eta_bound kl uniform_zero_bound).pairing_map i).indicator 1 μ = 0 := by
  classical
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Set.indicator_apply, if_neg (h0 i hi), mul_zero]

theorem sum_evaluates_at_matching_index (S : Finset ℕ) (F : ℕ → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) (n : ℕ)
    (hn : ⌈Real.log (μ / h) / η⌉ - 1 + kl = n) :
    ∑ i ∈ S, F i * ((Base.make_decay_params h η hh hη eta_bound kl uniform_zero_bound).pairing_map i).indicator 1 μ = if n ∈ S then F n else 0 := by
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

end partition_index_properties

theorem support_finite_window (hη : 0 < η) {m : ℕ} {g : ℤ → ℕ} (hgm : ∀ k, g k ≤ m)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    (grid_function_type.exists_J_prime_halved g).valid_encoding_structure_conditional_midpoint_protocol m 0 ⌈Real.log 2 / η⌉₊ := by
  have hs : ∀ k, g k ≠ 0 → 0 ≤ k ∧ k < (⌈Real.log 2 / η⌉₊ : ℤ) :=
    fun k hk => partition_index_properties.support_function_set hη (hg k hk).1 (hg k hk).2
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · simp only [grid_function_type.exists_J_prime_halved]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [grid_function_type.exists_J_prime_halved]
    split_ifs <;> simp
  · simp only [grid_function_type.exists_J_prime_halved]
    rw [if_neg]
    have := hgm k
    omega
  · have hj : j < g k := by
      by_contra hc
      exact kernel_nonzero_2 (by simp [grid_function_type.exists_J_prime_halved, hc])
    exact hs k (by omega)

theorem support_reindexing_shift (hη : 0 < η) (kl : ℕ) {g : ℤ → ℕ}
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    grid_function_type.exists_J_prime_halved g = Base.step_indicator_matrix kl ⌈Real.log 2 / η⌉₊ (fun i : ℕ => g ((i : ℤ) - kl)) := by
  have hs : ∀ k, g k ≠ 0 → 0 ≤ k ∧ k < (⌈Real.log 2 / η⌉₊ : ℤ) :=
    fun k hk => partition_index_properties.support_function_set hη (hg k hk).1 (hg k hk).2
  funext j k
  simp only [grid_function_type.exists_J_prime_halved, Base.step_indicator_matrix]
  by_cases hj : j < g k
  · obtain ⟨h0, h1⟩ := hs k (by omega)
    have e : (((k + kl).toNat : ℕ) : ℤ) - kl = k := by omega
    rw [if_pos hj, if_pos ⟨by omega, by omega, by rw [e]; exact hj⟩]
  · rw [if_neg hj, if_neg]
    rintro ⟨h0, -, h2⟩
    have e : (((k + kl).toNat : ℕ) : ℤ) - kl = k := by omega
    rw [e] at h2
    exact hj h2

theorem shifted_weight_equality (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50) (kl : ℕ) {g : ℤ → ℕ}
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (r l : ℕ) :
    scaled_weighted_indicator_sum (Base.make_decay_params h η hh hη eta_bound kl ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - kl)) r l =
      (piecewise_linear_weight_sieve_construction_estimates r g l).iterative_join h η := by
  have hs : ∀ k, g k ≠ 0 → 0 ≤ k ∧ k < (⌈Real.log 2 / η⌉₊ : ℤ) :=
    fun k hk => partition_index_properties.support_function_set hη (hg k hk).1 (hg k hk).2
  have key : ∀ (P : Prop) [Decidable P] (c x : ℝ≥0), (if P then c • x else 0) = (if P then c else 0) * x := by
    intro P _ c x
    split_ifs <;> simp
  have hK : (Base.make_decay_params h η hh hη eta_bound kl ⌈Real.log 2 / η⌉₊).K = kl + ⌈Real.log 2 / η⌉₊ := rfl
  funext j μ
  simp only [scaled_weighted_indicator_sum, grid_function_type.iterative_join, piecewise_linear_weight_sieve_construction_estimates, key]
  rw [hK]
  by_cases hμ : 0 < μ
  · rw [if_pos hμ]
    rcases lt_or_ge (⌈Real.log (μ / h) / η⌉ - 1 + kl) 0 with hz | hz
    · rw [partition_index_properties.sum_zero_when_disjoint hh hη eta_bound kl _ _ _ fun i _ hm => by
        have := ((partition_index_properties.membership_in_partition_set_partition_index_properties hh hη eta_bound kl _).1 hm).2
        omega]
      rw [if_neg]
      intro hj
      have := (hs (⌈Real.log (μ / h) / η⌉ - 1) (by omega)).1
      omega
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
      rw [partition_index_properties.sum_evaluates_at_matching_index hh hη eta_bound kl _ _ _ hμ n hn]
      have e : ((n : ℕ) : ℤ) - kl = ⌈Real.log (μ / h) / η⌉ - 1 := by omega
      simp only [Finset.mem_range, e]
      by_cases h1 : n < kl + ⌈Real.log 2 / η⌉₊
      · rw [if_pos h1]
      · rw [if_neg h1, if_neg]
        intro hj
        have := (hs (⌈Real.log (μ / h) / η⌉ - 1) (by omega)).2
        omega
  · rw [if_neg hμ]
    exact partition_index_properties.sum_zero_when_disjoint hh hη eta_bound kl _ _ _ fun i _ hm =>
      hμ ((partition_index_properties.membership_in_partition_set_partition_index_properties hh hη eta_bound kl _).1 hm).1

theorem support_index_bounds (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50) (kl : ℕ) {g : ℤ → ℕ}
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (i : ℕ)
    (hi : g ((i : ℤ) - kl) ≠ 0) :
    i < (Base.make_decay_params h η hh hη eta_bound kl ⌈Real.log 2 / η⌉₊).K ∧
      (Base.make_decay_params h η hh hη eta_bound kl ⌈Real.log 2 / η⌉₊).pairing_map i ⊆ Set.Icc (3 * (2 / 5 * h)) (4 * (2 / 5 * h)) := by
  obtain ⟨h0, h1⟩ := partition_index_properties.support_function_set hη (hg _ hi).1 (hg _ hi).2
  refine ⟨by show i < kl + ⌈Real.log 2 / η⌉₊; omega, ?_⟩
  intro μ hm
  obtain ⟨e1, e2⟩ := hg _ hi
  push_cast at e1 e2
  have q_bracket_bound : h * Real.exp (-(kl * η)) * Real.exp (i * η) = h * Real.exp (((i : ℝ) - kl) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have pm_identity : h * Real.exp (-(kl * η)) * Real.exp ((i + 1) * η) = h * Real.exp (((i : ℝ) - kl + 1) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [Parameters.pairing_map, Base.make_decay_params, Set.mem_Ioc, q_bracket_bound, pm_identity] at hm
  obtain ⟨m1, double_poly_map⟩ := hm
  have choice_2_aI1_n1_le_k0_2T := mul_le_mul_of_nonneg_left e1 hh.le
  have choice_a_n1_bound := mul_le_mul_of_nonneg_left e2 hh.le
  constructor <;> nlinarith

end spectral_character_approximation.sieve_construction_estimates.sieve_support_bounds
