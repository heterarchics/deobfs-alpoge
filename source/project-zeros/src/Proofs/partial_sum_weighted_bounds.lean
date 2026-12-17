module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Proofs.max_zero_clamp_bounds

@[expose] public section

noncomputable section
open scoped BigOperators

namespace spectral_character_approximation.modular_action_structure.support_function_variation

def partial_sum_partial_sum_weighted_bounds (f : ℕ → ℕ) (i : ℕ) : ℕ := ∑ k ∈ Finset.range i, f k

def sigma_family (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range h, μ i * ((partial_sum_partial_sum_weighted_bounds f (i + 1) - max j (partial_sum_partial_sum_weighted_bounds f i) : ℕ) : ℝ)

def cumulative_weighted_value (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (i : ℕ) : ℝ :=
  sigma_family h f μ (partial_sum_partial_sum_weighted_bounds f (i + 1)) + (partial_sum_partial_sum_weighted_bounds f (i + 1) : ℝ) * μ i

def clipped_weighted_value (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (i j : ℕ) : ℝ :=
  max 0 (cumulative_weighted_value h f μ i - (j : ℝ) * μ i)

variable {h : ℕ} {f : ℕ → ℕ} {μ : ℕ → ℝ}

theorem partial_sum_succ (i : ℕ) : partial_sum_partial_sum_weighted_bounds f (i + 1) = partial_sum_partial_sum_weighted_bounds f i + f i := Finset.sum_range_succ _ _

theorem partial_sum_monotone_partial_sum_weighted_bounds : Monotone (partial_sum_partial_sum_weighted_bounds f) :=
  monotone_nat_of_le_succ fun n => by rw [partial_sum_succ]; omega

theorem exists_index_in_cumulative_intervals {n k : ℕ} (hk : k < partial_sum_partial_sum_weighted_bounds f n) : ∃ i < n, partial_sum_partial_sum_weighted_bounds f i ≤ k ∧ k < partial_sum_partial_sum_weighted_bounds f (i + 1) := by
  induction n with
  | zero => simp [partial_sum_partial_sum_weighted_bounds] at hk
  | succ n ih =>
    by_cases hk' : k < partial_sum_partial_sum_weighted_bounds f n
    · obtain ⟨i, hi, h1, h2⟩ := ih hk'
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨n, by omega, by omega, hk⟩

private theorem b_minus_max_succ_decomposition (a b j : ℕ) :
    b - max j a = b - max (j + 1) a + (if a ≤ j ∧ j < b then 1 else 0) := by
  simp only [Nat.max_def]
  split_ifs <;> omega

private theorem succ_difference_as_sum (j : ℕ) :
    sigma_family h f μ j - sigma_family h f μ (j + 1) =
      ∑ k ∈ Finset.range h, μ k * (if partial_sum_partial_sum_weighted_bounds f k ≤ j ∧ j < partial_sum_partial_sum_weighted_bounds f (k + 1) then 1 else 0) := by
  unfold sigma_family
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [b_minus_max_succ_decomposition (partial_sum_partial_sum_weighted_bounds f k) (partial_sum_partial_sum_weighted_bounds f (k + 1)) j]
  push_cast; ring

theorem succ_difference_single_term {i j : ℕ} (hi : i < h) (hj : partial_sum_partial_sum_weighted_bounds f i ≤ j) (hj' : j < partial_sum_partial_sum_weighted_bounds f (i + 1)) :
    sigma_family h f μ j - sigma_family h f μ (j + 1) = μ i := by
  rw [succ_difference_as_sum, Finset.sum_eq_single i]
  · rw [if_pos ⟨hj, hj'⟩, mul_one]
  · intro k _ hki
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · have := partial_sum_monotone_partial_sum_weighted_bounds (f := f) (show k + 1 ≤ i by omega); omega
    · have := partial_sum_monotone_partial_sum_weighted_bounds (f := f) (show i + 1 ≤ k by omega); omega
  · intro hi'; exact absurd (Finset.mem_range.2 hi) hi'

theorem zero_beyond_total {j : ℕ} (hj : partial_sum_partial_sum_weighted_bounds f h ≤ j) : sigma_family h f μ j = 0 := by
  unfold sigma_family
  refine Finset.sum_eq_zero fun i hi => ?_
  have := partial_sum_monotone_partial_sum_weighted_bounds (f := f) (show i + 1 ≤ h from Finset.mem_range.1 hi)
  rw [Nat.sub_eq_zero_of_le (le_trans (le_trans this hj) (le_max_left _ _)), Nat.cast_zero, mul_zero]

theorem gl2_maps_zero_to_three : sigma_family h f μ 0 = ∑ i ∈ Finset.range h, (f i : ℝ) * μ i := by
  unfold sigma_family
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [max_eq_right (Nat.zero_le _), partial_sum_succ, Nat.add_sub_cancel_left]
  ring

theorem nonneg_partial_sum_weighted_bounds_2 (hμ : ∀ i < h, 0 ≤ μ i) (j : ℕ) : 0 ≤ sigma_family h f μ j := Finset.sum_nonneg fun i hi => mul_nonneg (hμ i (Finset.mem_range.1 hi)) (Nat.cast_nonneg _)

theorem antitone_partial_sum_weighted_bounds (hμ : ∀ i < h, 0 ≤ μ i) : Antitone (sigma_family h f μ) := by
  intro a b hab
  unfold sigma_family
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hμ i (Finset.mem_range.1 hi))
  exact_mod_cast Nat.sub_le_sub_left (max_le_max hab le_rfl) _

theorem decrement_antitone (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {j k : ℕ} (hjk : j ≤ k) :
    sigma_family h f μ k - sigma_family h f μ (k + 1) ≤ sigma_family h f μ j - sigma_family h f μ (j + 1) := by
  by_cases hk : partial_sum_partial_sum_weighted_bounds f h ≤ k
  · rw [zero_beyond_total hk, zero_beyond_total (show partial_sum_partial_sum_weighted_bounds f h ≤ k + 1 by omega), sub_zero]
    exact sub_nonneg.2 (antitone_partial_sum_weighted_bounds hμ (Nat.le_succ j))
  · push_neg at hk
    obtain ⟨b, hb, hb1, hb2⟩ := exists_index_in_cumulative_intervals hk
    obtain ⟨a, ha, imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := exists_index_in_cumulative_intervals (lt_of_le_of_lt hjk hk)
    rw [succ_difference_single_term hb hb1 hb2, succ_difference_single_term ha imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer]
    apply hanti a b _ hb
    by_contra hc
    have := partial_sum_monotone_partial_sum_weighted_bounds (f := f) (show b + 1 ≤ a by omega)
    omega

theorem upper_bound_partial_sum_weighted_bounds (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i) (j : ℕ) :
    sigma_family h f μ j ≤ (partial_sum_partial_sum_weighted_bounds f h : ℝ) * μ 0 := by
  calc sigma_family h f μ j ≤ sigma_family h f μ 0 := antitone_partial_sum_weighted_bounds hμ (Nat.zero_le j)
    _ = ∑ i ∈ Finset.range h, (f i : ℝ) * μ i := gl2_maps_zero_to_three
    _ ≤ ∑ i ∈ Finset.range h, (f i : ℝ) * μ 0 :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hanti 0 i (Nat.zero_le i) (Finset.mem_range.1 hi)) (Nat.cast_nonneg _)
    _ = (partial_sum_partial_sum_weighted_bounds f h : ℝ) * μ 0 := by unfold partial_sum_partial_sum_weighted_bounds; rw [Nat.cast_sum, Finset.sum_mul]

theorem linear_in_interval {i j : ℕ} (hi : i < h) (hj : partial_sum_partial_sum_weighted_bounds f i ≤ j) (hj' : j ≤ partial_sum_partial_sum_weighted_bounds f (i + 1)) :
    sigma_family h f μ j = cumulative_weighted_value h f μ i - (j : ℝ) * μ i := by
  have key : ∀ d j, j + d = partial_sum_partial_sum_weighted_bounds f (i + 1) → partial_sum_partial_sum_weighted_bounds f i ≤ j →
      sigma_family h f μ j = sigma_family h f μ (partial_sum_partial_sum_weighted_bounds f (i + 1)) + (d : ℝ) * μ i := by
    intro d; induction d with
    | zero => intro j hj _; rw [← hj]; simp
    | succ d ih =>
      intro j hj hj0
      have hs := succ_difference_single_term (μ := μ) hi hj0 (show j < partial_sum_partial_sum_weighted_bounds f (i + 1) by omega)
      have h1 := ih (j + 1) (by omega) (by omega)
      have h2 : sigma_family h f μ j = sigma_family h f μ (j + 1) + μ i := by linarith
      rw [h2, h1]
      push_cast
      ring
  rw [key (partial_sum_partial_sum_weighted_bounds f (i + 1) - j) j (by omega) hj]
  unfold cumulative_weighted_value; rw [Nat.cast_sub hj']; ring

private theorem decrement_upper_bound_beyond (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i j : ℕ} (hi : i < h) (hj : partial_sum_partial_sum_weighted_bounds f (i + 1) ≤ j) :
    sigma_family h f μ j - sigma_family h f μ (j + 1) ≤ μ i := by
  by_cases h_intro_57 : partial_sum_partial_sum_weighted_bounds f h ≤ j
  · rw [zero_beyond_total h_intro_57, zero_beyond_total (show partial_sum_partial_sum_weighted_bounds f h ≤ j + 1 by omega), sub_zero]
    exact hμ i hi
  · push_neg at h_intro_57
    obtain ⟨k, hk, h1, h2⟩ := exists_index_in_cumulative_intervals h_intro_57
    rw [succ_difference_single_term hk h1 h2]
    apply hanti i k _ hk
    by_contra hc
    have := partial_sum_monotone_partial_sum_weighted_bounds (f := f) (show k + 1 ≤ i + 1 by omega)
    omega

private theorem decrement_lower_bound_before (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i j : ℕ} (hi : i < h) (hj : j < partial_sum_partial_sum_weighted_bounds f i) :
    μ i ≤ sigma_family h f μ j - sigma_family h f μ (j + 1) := by
  obtain ⟨k, hk, h1, h2⟩ := exists_index_in_cumulative_intervals (lt_of_lt_of_le hj (partial_sum_monotone_partial_sum_weighted_bounds (f := f) hi.le))
  rw [succ_difference_single_term hk h1 h2]
  apply hanti k i _ hi
  by_contra hc
  have := partial_sum_monotone_partial_sum_weighted_bounds (f := f) (show i ≤ k by omega)
  omega

theorem lower_bound_linear_partial_sum_weighted_bounds (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i : ℕ} (hi : i < h) (j : ℕ) : cumulative_weighted_value h f μ i - (j : ℝ) * μ i ≤ sigma_family h f μ j := by
  have bound_monotone_exponent : ∀ d, cumulative_weighted_value h f μ i - ((partial_sum_partial_sum_weighted_bounds f (i + 1) + d : ℕ) : ℝ) * μ i ≤
      sigma_family h f μ (partial_sum_partial_sum_weighted_bounds f (i + 1) + d) := by
    intro d; induction d with
    | zero =>
      simp only [add_zero]; exact (linear_in_interval hi (partial_sum_monotone_partial_sum_weighted_bounds (Nat.le_succ i)) le_rfl).ge
    | succ d ih =>
      have hs := decrement_upper_bound_beyond hμ hanti hi (show partial_sum_partial_sum_weighted_bounds f (i + 1) ≤ partial_sum_partial_sum_weighted_bounds f (i + 1) + d by omega)
      rw [← add_assoc]
      push_cast at ih hs ⊢
      linarith
  have h_equiv_2 : ∀ d, d ≤ partial_sum_partial_sum_weighted_bounds f i → cumulative_weighted_value h f μ i - ((partial_sum_partial_sum_weighted_bounds f i - d : ℕ) : ℝ) * μ i ≤
      sigma_family h f μ (partial_sum_partial_sum_weighted_bounds f i - d) := by
    intro d; induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]; exact (linear_in_interval hi le_rfl (partial_sum_monotone_partial_sum_weighted_bounds (Nat.le_succ i))).ge
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have hs := decrement_lower_bound_before hanti hi (show partial_sum_partial_sum_weighted_bounds f i - (d + 1) < partial_sum_partial_sum_weighted_bounds f i by omega)
      rw [show partial_sum_partial_sum_weighted_bounds f i - (d + 1) + 1 = partial_sum_partial_sum_weighted_bounds f i - d by omega] at hs
      rw [Nat.cast_sub (by omega : d ≤ partial_sum_partial_sum_weighted_bounds f i)] at ih'
      rw [Nat.cast_sub hd]
      push_cast at ih' ⊢
      linarith
  rcases le_total j (partial_sum_partial_sum_weighted_bounds f i) with hj | hj
  · have := h_equiv_2 (partial_sum_partial_sum_weighted_bounds f i - j) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj] at this
  · by_cases hj2 : j ≤ partial_sum_partial_sum_weighted_bounds f (i + 1)
    · exact (linear_in_interval hi hj hj2).ge
    · have := bound_monotone_exponent (j - partial_sum_partial_sum_weighted_bounds f (i + 1))
      rwa [show partial_sum_partial_sum_weighted_bounds f (i + 1) + (j - partial_sum_partial_sum_weighted_bounds f (i + 1)) = j by omega] at this

theorem le_partial_sum_weighted_bounds (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i : ℕ} (hi : i < h) (j : ℕ) : clipped_weighted_value h f μ i j ≤ sigma_family h f μ j := by
  unfold clipped_weighted_value
  exact max_le (nonneg_partial_sum_weighted_bounds_2 hμ j) (lower_bound_linear_partial_sum_weighted_bounds hμ hanti hi j)

theorem nonneg_partial_sum_weighted_bounds_3 (i j : ℕ) : 0 ≤ clipped_weighted_value h f μ i j := by unfold clipped_weighted_value; exact le_max_left _ _

theorem partial_sum_formula_partial_sum_weighted_bounds (hμ : ∀ i < h, 0 ≤ μ i) {i j : ℕ} (hi : i < h) (hj : j < f i) :
    clipped_weighted_value h f μ i j = cumulative_weighted_value h f μ i - (j : ℝ) * μ i := by
  unfold clipped_weighted_value
  apply max_eq_right
  have h1 : (j : ℝ) ≤ partial_sum_partial_sum_weighted_bounds f (i + 1) := by exact_mod_cast (show j ≤ partial_sum_partial_sum_weighted_bounds f (i + 1) by rw [partial_sum_succ]; omega)
  have h2 := mul_le_mul_of_nonneg_right h1 (hμ i hi)
  have h3 := nonneg_partial_sum_weighted_bounds_2 (f := f) hμ (partial_sum_partial_sum_weighted_bounds f (i + 1))
  unfold cumulative_weighted_value
  linarith

theorem partial_sum_antitone {i : ℕ} (h_is_integral_8 : 0 ≤ μ i) : Antitone (clipped_weighted_value h f μ i) := by
  intro a b hab
  unfold clipped_weighted_value
  apply max_le_max le_rfl
  have h1 : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h2 := mul_le_mul_of_nonneg_right h1 h_is_integral_8
  linarith

theorem partial_sum_step_bounds {i : ℕ} (h_is_integral_8 : 0 ≤ μ i) (j : ℕ) :
    0 ≤ clipped_weighted_value h f μ i j - clipped_weighted_value h f μ i (j + 1) ∧
      clipped_weighted_value h f μ i j - clipped_weighted_value h f μ i (j + 1) ≤ μ i := by
  have e : clipped_weighted_value h f μ i (j + 1) = max 0 ((cumulative_weighted_value h f μ i - (j : ℝ) * μ i) - μ i) := by
    unfold clipped_weighted_value; congr 1; push_cast; ring
  rw [e]
  unfold clipped_weighted_value
  exact spectral_character_approximation.modular_action_structure.max_zero_clamp.eval_leaf_exists h_is_integral_8

theorem partial_sum_step_dichotomy {i : ℕ} (h_is_integral_8 : 0 ≤ μ i) (j : ℕ) :
    clipped_weighted_value h f μ i j - clipped_weighted_value h f μ i (j + 1) = μ i ∨ clipped_weighted_value h f μ i (j + 1) = 0 := by
  have e : clipped_weighted_value h f μ i (j + 1) = max 0 ((cumulative_weighted_value h f μ i - (j : ℝ) * μ i) - μ i) := by
    unfold clipped_weighted_value; congr 1; push_cast; ring
  rw [e]
  unfold clipped_weighted_value
  exact spectral_character_approximation.modular_action_structure.max_zero_clamp.max_zero_clamp_dichotomy h_is_integral_8

theorem partial_sum_total_formula (hμ : ∀ i < h, 0 ≤ μ i) {i : ℕ} (hi : i < h) :
    ∑ j ∈ Finset.range (f i), clipped_weighted_value h f μ i j =
      (f i : ℝ) * cumulative_weighted_value h f μ i - μ i * ((f i).choose 2 : ℝ) := by
  have e : ∀ j ∈ Finset.range (f i), clipped_weighted_value h f μ i j = cumulative_weighted_value h f μ i - (j : ℝ) * μ i :=
    fun j hj => partial_sum_formula_partial_sum_weighted_bounds hμ hi (Finset.mem_range.1 hj)
  rw [Finset.sum_congr rfl e,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul,
    spectral_character_approximation.modular_action_structure.max_zero_clamp.sum_range_eq_choose_two]
  ring

theorem block_sum_formula {i : ℕ} (hi : i < h) :
    ∑ j ∈ Finset.Ico (partial_sum_partial_sum_weighted_bounds f i) (partial_sum_partial_sum_weighted_bounds f (i + 1)), sigma_family h f μ j =
      (f i : ℝ) * sigma_family h f μ (partial_sum_partial_sum_weighted_bounds f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ) := by
  have hc := partial_sum_succ (f := f) i
  rw [Finset.sum_Ico_eq_sum_range, show partial_sum_partial_sum_weighted_bounds f (i + 1) - partial_sum_partial_sum_weighted_bounds f i = f i by omega]
  have e : ∀ k ∈ Finset.range (f i), sigma_family h f μ (partial_sum_partial_sum_weighted_bounds f i + k) =
      sigma_family h f μ (partial_sum_partial_sum_weighted_bounds f (i + 1)) + ((f i : ℝ) * μ i - (k : ℝ) * μ i) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [linear_in_interval (j := partial_sum_partial_sum_weighted_bounds f i + k) hi (by omega) (by omega)]
    unfold cumulative_weighted_value
    rw [hc]
    push_cast; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.sum_mul, spectral_character_approximation.modular_action_structure.max_zero_clamp.sum_range_eq_choose_two,
    Nat.cast_choose_two ℝ, Nat.cast_choose_two ℝ]
  push_cast; ring

theorem finsum_support_sigma :
    ∑ j ∈ Finset.range (partial_sum_partial_sum_weighted_bounds f h), sigma_family h f μ j =
      ∑ i ∈ Finset.range h,
        ((f i : ℝ) * sigma_family h f μ (partial_sum_partial_sum_weighted_bounds f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ)) := by
  have key : ∀ n ≤ h, ∑ j ∈ Finset.range (partial_sum_partial_sum_weighted_bounds f n), sigma_family h f μ j =
      ∑ i ∈ Finset.range n,
        ((f i : ℝ) * sigma_family h f μ (partial_sum_partial_sum_weighted_bounds f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ)) := by
    intro n; induction n with
    | zero => intro _; simp [partial_sum_partial_sum_weighted_bounds]
    | succ n ih =>
      intro hn
      rw [← Finset.sum_range_add_sum_Ico _ (partial_sum_monotone_partial_sum_weighted_bounds (f := f) (Nat.le_succ n)), ih (by omega),
        block_sum_formula (i := n) (by omega), Finset.sum_range_succ]
  exact key h le_rfl

theorem difference_of_sums_identity (hμ : ∀ i < h, 0 ≤ μ i) :
    ∑ i ∈ Finset.range h, ∑ j ∈ Finset.range (f i), clipped_weighted_value h f μ i j -
        ∑ j ∈ Finset.range (partial_sum_partial_sum_weighted_bounds f h), sigma_family h f μ j =
      ∑ i ∈ Finset.range h, (f i : ℝ) * μ i * (partial_sum_partial_sum_weighted_bounds f i : ℝ) := by
  rw [finsum_support_sigma, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [partial_sum_total_formula hμ (Finset.mem_range.1 hi)]
  unfold cumulative_weighted_value
  rw [partial_sum_succ, Nat.cast_choose_two ℝ, Nat.cast_choose_two ℝ]
  push_cast; ring

open scoped Classical in
def drop (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (t : ℝ) (i : ℕ) : ℝ :=
  if Int.fract (cumulative_weighted_value h f μ i / μ i) * μ i < t then Int.fract (cumulative_weighted_value h f μ i / μ i) * μ i else 0

def adjusted_partial_sum (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (t : ℝ) (i j : ℕ) : ℝ :=
  max 0 (cumulative_weighted_value h f μ i - (j : ℝ) * μ i - drop h f μ t i)

private theorem drop_nonneg_drop_distance_truncation {t : ℝ} {i : ℕ} (h_is_integral_8 : 0 ≤ μ i) : 0 ≤ drop h f μ t i := by
  unfold drop
  split_ifs
  · exact mul_nonneg (Int.fract_nonneg _) h_is_integral_8
  · exact le_rfl

private theorem drop_lt_t {t : ℝ} (ht : 0 < t) (i : ℕ) : drop h f μ t i < t := by
  unfold drop
  split_ifs with hc
  · exact hc
  · exact ht

theorem adjusted_le_partial {t : ℝ} {i : ℕ} (h_is_integral_8 : 0 ≤ μ i) (j : ℕ) :
    adjusted_partial_sum h f μ t i j ≤ clipped_weighted_value h f μ i j := by
  unfold adjusted_partial_sum clipped_weighted_value
  have := drop_nonneg_drop_distance_truncation (h := h) (f := f) (t := t) h_is_integral_8
  exact max_le_max le_rfl (by linarith)

theorem adjusted_gt_partial_minus_t {t : ℝ} (ht : 0 < t) {i : ℕ} (h_is_integral_8 : 0 ≤ μ i) (j : ℕ) :
    clipped_weighted_value h f μ i j - t < adjusted_partial_sum h f μ t i j := by
  unfold adjusted_partial_sum clipped_weighted_value
  have hd := drop_lt_t (h := h) (f := f) (μ := μ) ht i
  rcases le_total 0 (cumulative_weighted_value h f μ i - (j : ℝ) * μ i) with hx | hx
  · rw [max_eq_right hx]
    have := le_max_right 0 (cumulative_weighted_value h f μ i - (j : ℝ) * μ i - drop h f μ t i)
    linarith
  · rw [max_eq_left hx]
    have := le_max_left 0 (cumulative_weighted_value h f μ i - (j : ℝ) * μ i - drop h f μ t i)
    linarith

theorem adjusted_step_dichotomy (hμ : ∀ i < h, 0 ≤ μ i) {t : ℝ} (ht : 0 < t) {i : ℕ} (hi : i < h)
    (htμ : t ≤ μ i) (j : ℕ) :
    adjusted_partial_sum h f μ t i j - adjusted_partial_sum h f μ t i (j + 1) = 0 ∨
      (t ≤ adjusted_partial_sum h f μ t i j - adjusted_partial_sum h f μ t i (j + 1) ∧
        adjusted_partial_sum h f μ t i j - adjusted_partial_sum h f μ t i (j + 1) ≤ μ i) := by
  have l_ne_one : adjusted_partial_sum h f μ t i (j + 1) =
      max 0 (cumulative_weighted_value h f μ i - (j : ℝ) * μ i - drop h f μ t i - μ i) := by
    unfold adjusted_partial_sum; congr 1; push_cast; ring
  rw [l_ne_one]
  exact spectral_character_approximation.modular_action_structure.max_zero_clamp.max_zero_clamp_with_offset ht htμ j _ rfl

theorem adjusted_sum_lower_bound {t : ℝ} (ht : 0 < t) {i : ℕ} (h_is_integral_8 : 0 ≤ μ i) :
    ∑ j ∈ Finset.range (f i), clipped_weighted_value h f μ i j - (f i : ℝ) * t ≤
      ∑ j ∈ Finset.range (f i), adjusted_partial_sum h f μ t i j := by
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (f i)) =>
    (adjusted_gt_partial_minus_t (h := h) (f := f) (μ := μ) ht h_is_integral_8 j).le
  rwa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this

end spectral_character_approximation.modular_action_structure.support_function_variation

