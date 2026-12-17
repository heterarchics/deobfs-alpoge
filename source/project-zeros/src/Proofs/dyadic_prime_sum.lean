module

public import Mathlib

@[expose] public section

namespace additive_combinatorics_sieve

open Real

theorem floor_logb_two_sandwich {r : ℝ} (hr : 1 ≤ r) :
    (2 : ℝ) ^ ⌊Real.logb 2 r⌋₊ ≤ r ∧ r < 2 * (2 : ℝ) ^ ⌊Real.logb 2 r⌋₊ := by
  have ht : 0 ≤ Real.logb 2 r := Real.logb_nonneg one_lt_two hr
  have hr0 : 0 < r := by linarith
  have e : (2 : ℝ) ^ Real.logb 2 r = r := Real.rpow_logb two_pos (by norm_num) hr0
  constructor
  · calc (2 : ℝ) ^ ⌊Real.logb 2 r⌋₊ = (2 : ℝ) ^ (⌊Real.logb 2 r⌋₊ : ℝ) :=
          (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 r :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le ht)
      _ = r := e
  · calc r = (2 : ℝ) ^ Real.logb 2 r := e.symm
      _ < (2 : ℝ) ^ ((⌊Real.logb 2 r⌋₊ : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Nat.lt_floor_add_one _)
      _ = 2 * (2 : ℝ) ^ ⌊Real.logb 2 r⌋₊ := by
          rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_natCast, mul_comm]

open scoped Classical in
theorem dyadic_interval_prime_sum (P : Set ℕ) {x₀ X c : ℝ} (hx₀ : 1 ≤ x₀) (hX : x₀ ≤ X)
    (hc : c ≤ ∑ q ∈ Finset.Icc ⌈x₀⌉₊ ⌊X⌋₊ with q ∈ P, (1 : ℝ) / q) :
    ∃ j ≤ ⌊Real.logb 2 (X / x₀)⌋₊, (2 : ℝ) ^ j * x₀ ≤ X ∧
      c / (⌊Real.logb 2 (X / x₀)⌋₊ + 1) ≤
        ∑ q ∈ Finset.Icc ⌈(2 : ℝ) ^ j * x₀⌉₊ ⌊2 * ((2 : ℝ) ^ j * x₀)⌋₊ with q ∈ P, (1 : ℝ) / q := by
  set J := ⌊Real.logb 2 (X / x₀)⌋₊ with left_kernel_of_one_minus_eps
  have h_x0_ne_zero : 0 < x₀ := by linarith
  set S := (Finset.Icc ⌈x₀⌉₊ ⌊X⌋₊).filter (· ∈ P) with hS
  set twisted_determinant : ℕ → ℕ := fun q => ⌊Real.logb 2 (q / x₀)⌋₊ with differentiability_of_specific_matrix_map
  have hmem : ∀ q ∈ S, x₀ ≤ q ∧ (q : ℝ) ≤ X := fun q hq => by
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hq
    exact ⟨Nat.ceil_le.mp hq.1.1, (Nat.le_floor_iff (by linarith)).mp hq.1.2⟩
  have hmaps : ∀ q ∈ S, twisted_determinant q ∈ Finset.range (J + 1) := fun q hq => by
    rw [Finset.mem_range, Nat.lt_succ_iff, differentiability_of_specific_matrix_map, left_kernel_of_one_minus_eps]
    refine Nat.floor_le_floor (Real.logb_le_logb_of_le one_lt_two ?_ ?_)
    · exact div_pos (by linarith [(hmem q hq).1]) h_x0_ne_zero
    · exact div_le_div_of_nonneg_right (hmem q hq).2 h_x0_ne_zero.le
  have last_component_7 := Finset.sum_fiberwise_of_maps_to hmaps (fun q => (1 : ℝ) / q)
  have h_claim : ∀ j ∈ Finset.range (J + 1),
      ∑ q ∈ S with twisted_determinant q = j, (1 : ℝ) / q ≤
        ∑ q ∈ Finset.Icc ⌈(2 : ℝ) ^ j * x₀⌉₊ ⌊2 * ((2 : ℝ) ^ j * x₀)⌋₊ with q ∈ P,
          (1 : ℝ) / q := by
    intro j _
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun q _ _ => by positivity)
    rw [Finset.mem_filter] at hq
    obtain ⟨q_in_set, q_pow_ne_zero⟩ := hq
    have integral_valued_implies_bounded_denominator := hmem q q_in_set
    have hr : 1 ≤ (q : ℝ) / x₀ := (one_le_div h_x0_ne_zero).mpr integral_valued_implies_bounded_denominator.1
    obtain ⟨hlo, hhi⟩ := floor_logb_two_sandwich hr
    have h_qj_ne_zero : ⌊Real.logb 2 ((q : ℝ) / x₀)⌋₊ = j := q_pow_ne_zero
    rw [h_qj_ne_zero] at hlo hhi
    rw [le_div_iff₀ h_x0_ne_zero] at hlo
    rw [div_lt_iff₀ h_x0_ne_zero] at hhi
    rw [Finset.mem_filter, Finset.mem_Icc]
    rw [hS, Finset.mem_filter] at q_in_set
    refine ⟨⟨Nat.ceil_le.mpr hlo, Nat.le_floor (by linarith)⟩, q_in_set.2⟩
  have kernel_nonzero_2 : (Finset.range (J + 1)).Nonempty := Finset.nonempty_range_add_one
  have hle : ∑ _j ∈ Finset.range (J + 1), c / ((J : ℝ) + 1) ≤
      ∑ j ∈ Finset.range (J + 1),
        ∑ q ∈ Finset.Icc ⌈(2 : ℝ) ^ j * x₀⌉₊ ⌊2 * ((2 : ℝ) ^ j * x₀)⌋₊ with q ∈ P,
          (1 : ℝ) / q := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : ((J + 1 : ℕ) : ℝ) * (c / ((J : ℝ) + 1)) = c := by
      push_cast
      field_simp
    rw [this]
    calc c ≤ ∑ q ∈ S, (1 : ℝ) / q := hc
      _ = _ := last_component_7.symm
      _ ≤ _ := Finset.sum_le_sum h_claim
  obtain ⟨j, hj, h_degree_bound_2⟩ := Finset.exists_le_of_sum_le kernel_nonzero_2 hle
  have witness_exists : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine ⟨j, witness_exists, ?_, h_degree_bound_2⟩
  have hr : 1 ≤ X / x₀ := (one_le_div h_x0_ne_zero).mpr hX
  have h2 := (floor_logb_two_sandwich hr).1
  rw [← left_kernel_of_one_minus_eps, le_div_iff₀ h_x0_ne_zero] at h2
  calc (2 : ℝ) ^ j * x₀ ≤ (2 : ℝ) ^ J * x₀ := by
        gcongr
        exact one_le_two
    _ ≤ X := h2

open scoped Classical in
theorem prime_sum_log_weighted_bound (P : Set ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    Y * Real.log Y * ∑ q ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with q ∈ P, (1 : ℝ) / q ≤
      ∑ q ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with q ∈ P, Real.log q := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hq
  have h_root_exists_2 : Y ≤ q := Nat.ceil_le.mp hq.1.1
  have zero_character_bounded_denominator : 0 < (q : ℝ) := by linarith
  have h_extra_bound_2 : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hlq : Real.log Y ≤ Real.log q := Real.log_le_log (by linarith) h_root_exists_2
  rw [mul_one_div, div_le_iff₀ zero_character_bounded_denominator]
  nlinarith

end additive_combinatorics_sieve
