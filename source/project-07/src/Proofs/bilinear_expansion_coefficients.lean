module
public import Mathlib

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main.test_matrix_bilinear_expansion
open Finset

def bilinear_form_eval_test_matrix_bilinear_expansion (γ : ℕ → ℕ → ℝ) (u v : ℝ) : ℝ :=
  ∑ i ∈ range 5, ∑ j ∈ range 4, γ i j * u ^ i * v ^ j

def partial_derivative_coeff_test_matrix_bilinear_expansion (γ : ℕ → ℕ → ℝ) (k l : ℕ) (u v : ℝ) : ℝ :=
  ∑ i ∈ range 5, ∑ j ∈ range 4,
    γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l)

def weighted_degree_bound_test_matrix_bilinear_expansion (γ : ℕ → ℕ → ℝ) (W : ℕ) : Prop := ∀ i j, γ i j ≠ 0 → 12 * i + 18 * j ≤ W

def norm_sum_coefficients (γ : ℕ → ℕ → ℝ) : ℝ := ∑ i ∈ range 5, ∑ j ∈ range 4, |γ i j| * 2 ^ i * 2 ^ j

def truncated_bilinear_expansion (γ : ℕ → ℕ → ℝ) (N : ℕ) (u v m t : ℝ) : ℝ :=
  ∑ k ∈ range 5, ∑ l ∈ range 4, if k + l < N then partial_derivative_coeff_test_matrix_bilinear_expansion γ k l u v * m ^ l * t ^ (k + l) else 0

theorem coefficient_00_equals_base (γ : ℕ → ℕ → ℝ) (u v : ℝ) :
    partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 0 u v = bilinear_form_eval_test_matrix_bilinear_expansion γ u v := by
  simp [partial_derivative_coeff_test_matrix_bilinear_expansion, bilinear_form_eval_test_matrix_bilinear_expansion]

theorem binomial_expansion_finite {i n : ℕ} (hi : i < n) (x y : ℝ) :
    (x + y) ^ i = ∑ k ∈ range n, (i.choose k : ℝ) * x ^ (i - k) * y ^ k := by
  rw [add_comm, add_pow]
  have hsub : range (i + 1) ⊆ range n := range_subset_range.2 (by omega)
  rw [← sum_subset hsub]
  · exact sum_congr rfl fun k _ => by ring
  · intro k _ hk
    rw [mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem base_shifted_bilinear_decomposition (γ : ℕ → ℕ → ℝ) (u v a b : ℝ) :
    bilinear_form_eval_test_matrix_bilinear_expansion γ (u + a) (v + b) =
      ∑ k ∈ range 5, ∑ l ∈ range 4, partial_derivative_coeff_test_matrix_bilinear_expansion γ k l u v * a ^ k * b ^ l := by
  unfold bilinear_form_eval_test_matrix_bilinear_expansion partial_derivative_coeff_test_matrix_bilinear_expansion
  calc ∑ i ∈ range 5, ∑ j ∈ range 4, γ i j * (u + a) ^ i * (v + b) ^ j
      = ∑ i ∈ range 5, ∑ j ∈ range 4, ∑ k ∈ range 5, ∑ l ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := by
        refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
        rw [binomial_expansion_finite (mem_range.1 hi), binomial_expansion_finite (mem_range.1 hj), mul_assoc,
          sum_mul_sum, mul_sum]
        exact sum_congr rfl fun k _ => by rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
    _ = ∑ i ∈ range 5, ∑ k ∈ range 5, ∑ j ∈ range 4, ∑ l ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_congr rfl fun i _ => sum_comm
    _ = ∑ k ∈ range 5, ∑ i ∈ range 5, ∑ j ∈ range 4, ∑ l ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_comm
    _ = ∑ k ∈ range 5, ∑ i ∈ range 5, ∑ l ∈ range 4, ∑ j ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_comm
    _ = ∑ k ∈ range 5, ∑ l ∈ range 4, ∑ i ∈ range 5, ∑ j ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_congr rfl fun k _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
        rw [sum_mul, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_mul, sum_mul]

theorem coefficient_vanishes_beyond_weight {γ : ℕ → ℕ → ℝ} {W : ℕ} (h : weighted_degree_bound_test_matrix_bilinear_expansion γ W) {k l : ℕ}
    (exists_compatible_beta : W < 12 * k + 18 * l) (u v : ℝ) : partial_derivative_coeff_test_matrix_bilinear_expansion γ k l u v = 0 := by
  unfold partial_derivative_coeff_test_matrix_bilinear_expansion
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hγ : γ i j = 0
  · simp [hγ]
  have hw := h i j hγ
  by_cases hk : i < k
  · simp [Nat.choose_eq_zero_of_lt hk]
  by_cases hl : j < l
  · simp [Nat.choose_eq_zero_of_lt hl]
  omega

theorem norm_nonneg_test_matrix_bilinear_expansion (γ : ℕ → ℕ → ℝ) : 0 ≤ norm_sum_coefficients γ := by
  unfold norm_sum_coefficients
  positivity

theorem term_absolute_bound {γ : ℕ → ℕ → ℝ} {W : ℕ} (h : weighted_degree_bound_test_matrix_bilinear_expansion γ W) {i j : ℕ} (hi : i < 5)
    (hj : j < 4) (k l : ℕ) {K s u v : ℝ} (hK : 1 ≤ K) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12)
    (boolean_component_weight : |v| ≤ K * s ^ 18) :
    |γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l)| ≤
      |γ i j| * 2 ^ i * 2 ^ j * K ^ 7 * s ^ (W - 12 * k - 18 * l) := by
  have hs0 : 0 ≤ s := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hR : 0 ≤ |γ i j| * 2 ^ i * 2 ^ j * K ^ 7 * s ^ (W - 12 * k - 18 * l) := by positivity
  by_cases hγ : γ i j = 0
  · simp [hγ]
  have hw := h i j hγ
  by_cases hk : i < k
  · simpa [Nat.choose_eq_zero_of_lt hk] using hR
  by_cases hl : j < l
  · simpa [Nat.choose_eq_zero_of_lt hl] using hR
  have hc1 : (i.choose k : ℝ) ≤ 2 ^ i := by exact_mod_cast Nat.choose_le_two_pow i k
  have norm_inv_two_complex_le_one : (j.choose l : ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow j l
  have hu' : |u| ^ (i - k) ≤ (K * s ^ 12) ^ (i - k) := pow_le_pow_left₀ (abs_nonneg _) hu _
  have hv' : |v| ^ (j - l) ≤ (K * s ^ 18) ^ (j - l) := pow_le_pow_left₀ (abs_nonneg _) boolean_component_weight _
  have contrapositive_vanishing_witt_vector : K ^ (i - k + (j - l)) ≤ K ^ 7 := pow_le_pow_right₀ hK (by omega)
  have orthogonal_bracket_yields_scalar : s ^ (12 * (i - k) + 18 * (j - l)) ≤ s ^ (W - 12 * k - 18 * l) :=
    pow_le_pow_right₀ hs (by omega)
  have height_product_bound_height_invariance_and_dependence : (K * s ^ 12) ^ (i - k) * (K * s ^ 18) ^ (j - l) =
      K ^ (i - k + (j - l)) * s ^ (12 * (i - k) + 18 * (j - l)) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]
    ring
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast, Nat.abs_cast]
  calc |γ i j| * (i.choose k : ℝ) * (j.choose l : ℝ) * |u| ^ (i - k) * |v| ^ (j - l)
      = |γ i j| * (i.choose k : ℝ) * (j.choose l : ℝ) * (|u| ^ (i - k) * |v| ^ (j - l)) := by
        ring
    _ ≤ |γ i j| * 2 ^ i * 2 ^ j * ((K * s ^ 12) ^ (i - k) * (K * s ^ 18) ^ (j - l)) := by
        gcongr
    _ = |γ i j| * 2 ^ i * 2 ^ j * (K ^ (i - k + (j - l)) * s ^ (12 * (i - k) + 18 * (j - l))) := by
        rw [height_product_bound_height_invariance_and_dependence]
    _ ≤ |γ i j| * 2 ^ i * 2 ^ j * (K ^ 7 * s ^ (W - 12 * k - 18 * l)) := by
        gcongr
    _ = _ := by ring

theorem bilinear_coefficient_bound {γ : ℕ → ℕ → ℝ} {W : ℕ} (h : weighted_degree_bound_test_matrix_bilinear_expansion γ W) (k l : ℕ) {K s u v : ℝ}
    (hK : 1 ≤ K) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12) (boolean_component_weight : |v| ≤ K * s ^ 18) :
    |partial_derivative_coeff_test_matrix_bilinear_expansion γ k l u v| ≤ norm_sum_coefficients γ * K ^ 7 * s ^ (W - 12 * k - 18 * l) := by
  unfold partial_derivative_coeff_test_matrix_bilinear_expansion norm_sum_coefficients
  rw [sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  exact term_absolute_bound h (mem_range.1 hi) (mem_range.1 hj) k l hK hs hu boolean_component_weight

theorem truncated_term_approximation_error {γ : ℕ → ℕ → ℝ} {W N : ℕ} (h : weighted_degree_bound_test_matrix_bilinear_expansion γ W) (hN : 12 * N ≤ W)
    {K L s u v m t : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12)
    (boolean_component_weight : |v| ≤ K * s ^ 18) (hm : |m| ≤ L * s ^ 6) (ht : |t| ≤ s ^ 12) {k l : ℕ} (hl : l < 4) :
    |partial_derivative_coeff_test_matrix_bilinear_expansion γ k l u v * t ^ k * (m * t) ^ l -
        (if k + l < N then partial_derivative_coeff_test_matrix_bilinear_expansion γ k l u v * m ^ l * t ^ (k + l) else 0)| ≤
      norm_sum_coefficients γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) := by
  have hs0 : 0 ≤ s := by linarith
  have hK0 : 0 ≤ K := by linarith
  have l_pos : 0 ≤ L := by linarith
  have hB := norm_nonneg_test_matrix_bilinear_expansion γ
  have hR : 0 ≤ norm_sum_coefficients γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) := by positivity
  by_cases exists_compatible_beta : k + l < N
  · simp only [exists_compatible_beta, ↓reduceIte]
    have hz : partial_derivative_coeff_test_matrix_bilinear_expansion γ k l u v * t ^ k * (m * t) ^ l -
        partial_derivative_coeff_test_matrix_bilinear_expansion γ k l u v * m ^ l * t ^ (k + l) = 0 := by ring
    rw [hz, abs_zero]
    exact hR
  simp only [exists_compatible_beta, ↓reduceIte, sub_zero]
  by_cases hw : W < 12 * k + 18 * l
  · rw [coefficient_vanishes_beyond_weight h hw, zero_mul, zero_mul, abs_zero]
    exact hR
  have hT := bilinear_coefficient_bound h k l hK hs hu boolean_component_weight
  have hm' : |m| ^ l ≤ L ^ 3 * s ^ (6 * l) := by
    calc |m| ^ l ≤ (L * s ^ 6) ^ l := pow_le_pow_left₀ (abs_nonneg _) hm _
      _ = L ^ l * s ^ (6 * l) := by rw [mul_pow, ← pow_mul]
      _ ≤ L ^ 3 * s ^ (6 * l) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by omega)) (by positivity)
  have ht' : |t| ^ (k + l - N) ≤ (s ^ 12) ^ (k + l - N) := pow_le_pow_left₀ (abs_nonneg _) ht _
  have exp_nilpotent_intertiner : W - 12 * k - 18 * l + 6 * l + 12 * (k + l - N) = W - 12 * N := by omega
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_mul]
  calc |partial_derivative_coeff_test_matrix_bilinear_expansion γ k l u v| * |t| ^ k * (|m| * |t|) ^ l
      = |partial_derivative_coeff_test_matrix_bilinear_expansion γ k l u v| * |m| ^ l * (|t| ^ N * |t| ^ (k + l - N)) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega : N ≤ k + l), mul_pow, pow_add]
        ring
    _ ≤ (norm_sum_coefficients γ * K ^ 7 * s ^ (W - 12 * k - 18 * l)) * (L ^ 3 * s ^ (6 * l)) *
          (|t| ^ N * (s ^ 12) ^ (k + l - N)) := by
        gcongr
    _ = norm_sum_coefficients γ * K ^ 7 * L ^ 3 * |t| ^ N *
          s ^ (W - 12 * k - 18 * l + 6 * l + 12 * (k + l - N)) := by
        rw [← pow_mul, pow_add, pow_add]
        ring
    _ = _ := by rw [exp_nilpotent_intertiner]

theorem shifted_base_approximation_error {γ : ℕ → ℕ → ℝ} {W N : ℕ} (h : weighted_degree_bound_test_matrix_bilinear_expansion γ W) (hN : 12 * N ≤ W)
    {K L s u v m t : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12)
    (boolean_component_weight : |v| ≤ K * s ^ 18) (hm : |m| ≤ L * s ^ 6) (ht : |t| ≤ s ^ 12) :
    |bilinear_form_eval_test_matrix_bilinear_expansion γ (u + t) (v + m * t) - truncated_bilinear_expansion γ N u v m t| ≤
      20 * norm_sum_coefficients γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) := by
  rw [base_shifted_bilinear_decomposition]
  unfold truncated_bilinear_expansion
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  calc |∑ k ∈ range 5, ∑ l ∈ range 4, (partial_derivative_coeff_test_matrix_bilinear_expansion γ k l u v * t ^ k * (m * t) ^ l -
          if k + l < N then partial_derivative_coeff_test_matrix_bilinear_expansion γ k l u v * m ^ l * t ^ (k + l) else 0)|
      ≤ ∑ k ∈ range 5, ∑ l ∈ range 4, |partial_derivative_coeff_test_matrix_bilinear_expansion γ k l u v * t ^ k * (m * t) ^ l -
          if k + l < N then partial_derivative_coeff_test_matrix_bilinear_expansion γ k l u v * m ^ l * t ^ (k + l) else 0| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ k ∈ range 5, ∑ l ∈ range 4,
          norm_sum_coefficients γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) :=
        sum_le_sum fun k _ => sum_le_sum fun l hl =>
          truncated_term_approximation_error h hN hK hL hs hu boolean_component_weight hm ht (mem_range.1 hl)
    _ = _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        ring

theorem truncated_expansion_at_one (γ : ℕ → ℕ → ℝ) (u v m t : ℝ) :
    truncated_bilinear_expansion γ 1 u v m t = bilinear_form_eval_test_matrix_bilinear_expansion γ u v := by
  simp [truncated_bilinear_expansion, sum_range_succ, coefficient_00_equals_base]

theorem truncated_expansion_at_two (γ : ℕ → ℕ → ℝ) (u v m t : ℝ) :
    truncated_bilinear_expansion γ 2 u v m t =
      bilinear_form_eval_test_matrix_bilinear_expansion γ u v + (partial_derivative_coeff_test_matrix_bilinear_expansion γ 1 0 u v + partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 1 u v * m) * t := by
  simp [truncated_bilinear_expansion, sum_range_succ, coefficient_00_equals_base]
  ring

theorem truncated_expansion_at_three (γ : ℕ → ℕ → ℝ) (u v m t : ℝ) :
    truncated_bilinear_expansion γ 3 u v m t =
      bilinear_form_eval_test_matrix_bilinear_expansion γ u v + (partial_derivative_coeff_test_matrix_bilinear_expansion γ 1 0 u v + partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 1 u v * m) * t +
        (partial_derivative_coeff_test_matrix_bilinear_expansion γ 2 0 u v + partial_derivative_coeff_test_matrix_bilinear_expansion γ 1 1 u v * m + partial_derivative_coeff_test_matrix_bilinear_expansion γ 0 2 u v * m ^ 2) *
          t ^ 2 := by
  simp [truncated_bilinear_expansion, sum_range_succ, coefficient_00_equals_base]
  ring

theorem base_additive (γ δ : ℕ → ℕ → ℝ) (u v : ℝ) :
    bilinear_form_eval_test_matrix_bilinear_expansion (γ + δ) u v = bilinear_form_eval_test_matrix_bilinear_expansion γ u v + bilinear_form_eval_test_matrix_bilinear_expansion δ u v := by
  simp only [bilinear_form_eval_test_matrix_bilinear_expansion, Pi.add_apply, add_mul, sum_add_distrib]

theorem coefficient_additive (γ δ : ℕ → ℕ → ℝ) (k l : ℕ) (u v : ℝ) :
    partial_derivative_coeff_test_matrix_bilinear_expansion (γ + δ) k l u v = partial_derivative_coeff_test_matrix_bilinear_expansion γ k l u v + partial_derivative_coeff_test_matrix_bilinear_expansion δ k l u v := by
  simp only [partial_derivative_coeff_test_matrix_bilinear_expansion, Pi.add_apply, add_mul, sum_add_distrib]

theorem weighted_degree_bound_test_matrix_bilinear_expansion.add {γ δ : ℕ → ℕ → ℝ} {W : ℕ} (hγ : weighted_degree_bound_test_matrix_bilinear_expansion γ W) (hδ : weighted_degree_bound_test_matrix_bilinear_expansion δ W) :
    weighted_degree_bound_test_matrix_bilinear_expansion (γ + δ) W := by
  intro i j hij
  by_cases h0 : γ i j = 0
  · refine hδ i j fun hd => hij ?_
    simp [h0, hd]
  · exact hγ i j h0

theorem weighted_degree_bound_test_matrix_bilinear_expansion.mono {γ : ℕ → ℕ → ℝ} {W W' : ℕ} (h : weighted_degree_bound_test_matrix_bilinear_expansion γ W) (hW : W ≤ W') :
    weighted_degree_bound_test_matrix_bilinear_expansion γ W' :=
  fun i j hij => (h i j hij).trans hW

end bounded_height_framework.valid_construction.hilbert_irreducibility_main.test_matrix_bilinear_expansion
