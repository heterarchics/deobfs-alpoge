module
public import Mathlib

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open Classical in
def least_power_exceeding (P : ℕ) (x : ℝ) : ℕ := if h : ∃ k : ℕ, x ≤ (P : ℝ) ^ k then Nat.find h else 0

def power_bound_main_existence_theorem (P : ℕ) (x : ℝ) : ℕ := P ^ least_power_exceeding P x

def scaled_power_cubed (P : ℕ) (x : ℝ) (n : ℕ) : ℕ := power_bound_main_existence_theorem P x ^ (n + 3)

def approximation_numerator (P : ℕ) (x : ℝ) (n q j : ℕ) : ℕ := scaled_power_cubed P x n * (q / (scaled_power_cubed P x n * power_bound_main_existence_theorem P x ^ j))

def scaled_power_times_base (P : ℕ) (x : ℝ) (n : ℕ) : ℕ := scaled_power_cubed P x n * power_bound_main_existence_theorem P x

theorem power_bound_properties {P : ℕ} (hP : 2 ≤ P) {x : ℝ} (hx : 1 < x) :
    x ≤ power_bound_main_existence_theorem P x ∧ (power_bound_main_existence_theorem P x : ℝ) < P * x ∧ P ∣ power_bound_main_existence_theorem P x := by
  have hP1 : (1 : ℝ) < P := by exact_mod_cast (show 1 < P by omega)
  have h : ∃ k : ℕ, x ≤ (P : ℝ) ^ k := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x hP1
    exact ⟨n, hn.le⟩
  have key : x ≤ (P : ℝ) ^ least_power_exceeding P x ∧ 0 < least_power_exceeding P x ∧
      (P : ℝ) ^ (least_power_exceeding P x - 1) < x := by
    unfold least_power_exceeding
    simp only [h, ↓reduceDIte]
    have hpos : 0 < Nat.find h := (Nat.find_pos h).2 (by rw [pow_zero]; exact not_le.2 hx)
    exact ⟨Nat.find_spec h, hpos, not_le.1 (Nat.find_min h (Nat.sub_lt hpos one_pos))⟩
  obtain ⟨h1, hpos, h3⟩ := key
  unfold power_bound_main_existence_theorem
  refine ⟨by push_cast; exact h1, ?_, dvd_pow_self P hpos.ne'⟩
  push_cast
  rw [← Nat.sub_add_cancel (show 1 ≤ least_power_exceeding P x by omega), pow_succ']
  exact mul_lt_mul_of_pos_left h3 (by positivity)

private theorem power_bound_positivity (P : ℕ) (x : ℝ) : 0 < power_bound_main_existence_theorem P x := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · have h0 : least_power_exceeding 0 x = 0 := by
      unfold least_power_exceeding
      split_ifs with h
      · rw [Nat.find_eq_zero]
        obtain ⟨k, hk⟩ := h
        rw [pow_zero]
        refine hk.trans ?_
        rcases k with _ | k
        · simp
        · simp
      · rfl
    simp [power_bound_main_existence_theorem, h0]
  · unfold power_bound_main_existence_theorem
    exact pow_pos hP _

theorem divisibility_chain (P : ℕ) (x : ℝ) (n q j : ℕ) :
    scaled_power_cubed P x n ∣ approximation_numerator P x n q j ∧ scaled_power_cubed P x n ∣ scaled_power_times_base P x n ∧ power_bound_main_existence_theorem P x ∣ scaled_power_cubed P x n := by
  unfold approximation_numerator scaled_power_times_base scaled_power_cubed
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_pow_self _ (by omega)⟩

theorem approximation_error_bounds_main_existence_theorem (P : ℕ) (x : ℝ) (n q j : ℕ) :
    approximation_numerator P x n q j * power_bound_main_existence_theorem P x ^ j ≤ q ∧
      (q : ℝ) - scaled_power_cubed P x n * power_bound_main_existence_theorem P x ^ j ≤ approximation_numerator P x n q j * power_bound_main_existence_theorem P x ^ j := by
  have hΓ := power_bound_positivity P x
  have hs : 0 < scaled_power_cubed P x n := by unfold scaled_power_cubed; exact pow_pos hΓ _
  have hsG : 0 < scaled_power_cubed P x n * power_bound_main_existence_theorem P x ^ j := Nat.mul_pos hs (pow_pos hΓ _)
  have e : approximation_numerator P x n q j * power_bound_main_existence_theorem P x ^ j
      = q / (scaled_power_cubed P x n * power_bound_main_existence_theorem P x ^ j) * (scaled_power_cubed P x n * power_bound_main_existence_theorem P x ^ j) := by
    unfold approximation_numerator; ring
  refine ⟨by rw [e]; exact Nat.div_mul_le_self _ _, ?_⟩
  have h3 : q < approximation_numerator P x n q j * power_bound_main_existence_theorem P x ^ j + scaled_power_cubed P x n * power_bound_main_existence_theorem P x ^ j := by
    rw [e]; exact Nat.lt_div_mul_add hsG
  have h4 : (q : ℝ) < (approximation_numerator P x n q j : ℝ) * (power_bound_main_existence_theorem P x : ℝ) ^ j
      + (scaled_power_cubed P x n : ℝ) * (power_bound_main_existence_theorem P x : ℝ) ^ j := by exact_mod_cast h3
  linarith

theorem approximation_monotone_decreasing (P : ℕ) (x : ℝ) (n q j : ℕ) :
    approximation_numerator P x n q (j + 1) * power_bound_main_existence_theorem P x ≤ approximation_numerator P x n q j := by
  unfold approximation_numerator
  rw [pow_succ, ← mul_assoc (scaled_power_cubed P x n),
    ← Nat.div_div_eq_div_mul q (scaled_power_cubed P x n * power_bound_main_existence_theorem P x ^ j) (power_bound_main_existence_theorem P x),
    mul_assoc (scaled_power_cubed P x n)]
  exact Nat.mul_le_mul le_rfl (Nat.div_mul_le_self _ _)

theorem truncated_sum_bound_from_weighted_sum {P : ℕ} (hP : 2 ≤ P) {x : ℝ} (hx : 1 < x) (n q j : ℕ)
    (hq : scaled_power_cubed P x n * power_bound_main_existence_theorem P x ^ j ≤ q) : scaled_power_cubed P x n ≤ approximation_numerator P x n q j ∧ 0 < approximation_numerator P x n q j := by
  have hΓ := power_bound_positivity P x
  have hs : 0 < scaled_power_cubed P x n := by unfold scaled_power_cubed; exact pow_pos hΓ _
  have hsG : 0 < scaled_power_cubed P x n * power_bound_main_existence_theorem P x ^ j := Nat.mul_pos hs (pow_pos hΓ _)
  have ht : 0 < q / (scaled_power_cubed P x n * power_bound_main_existence_theorem P x ^ j) := Nat.div_pos hq hsG
  unfold approximation_numerator
  exact ⟨le_mul_of_one_le_right (Nat.zero_le _) ht, Nat.mul_pos hs ht⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
