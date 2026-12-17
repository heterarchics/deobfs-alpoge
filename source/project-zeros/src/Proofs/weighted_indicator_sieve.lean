module

public import Proofs.sieve_weighted_measure
public import Proofs.weighted_integral_cone
public import Proofs.additive_combinatorics_sieve_11

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant MeasureTheory

def coefficient_threshold_function (g : Parameters) (S : CoefficientData g) (hi s : ℝ) (P : ℕ) (i : ℕ) : ℝ :=
  if S.φ i ≠ 0 ∧ S.f i ≠ 0 ∧ 3 * hi / P ≤ g.β * Real.exp (i * g.η) then
    min (g.β * Real.exp (i * g.η)) (s / S.f i)
  else 0

def weighted_indicator_sum_additive_combinatorics_sieve (g : Parameters) (S : CoefficientData g) (hi s : ℝ) (P : ℕ) (scaled_power_matrix : ℝ) (k : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => ∑ i ∈ Finset.range g.K,
    ((((S.f i - (m + k) : ℕ) : ℝ) * coefficient_threshold_function g S hi s P i / scaled_power_matrix).toNNReal) * (g.pairing_map i).indicator 1 μ

private theorem g_fiber_injective {g : Parameters} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.pairing_map i) (hj : μ ∈ g.pairing_map j) :
    i = j := by
  have key : ∀ a b : ℕ, μ ∈ g.pairing_map a → μ ∈ g.pairing_map b → a < b → False := by
    intro a b ha hb hab
    have h1 : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η := by
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.h_eta_pos_4.le
    have h2 : g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.beta_pos_x.le
    simp only [Parameters.pairing_map, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j hi hj h).elim
  · exact h
  · exact (key j i hj hi h).elim

private theorem indicator_sum_selects_single_term {R : Type*} [Semiring R] {g : Parameters} (c : ℕ → R) {j : ℕ} (hj : j < g.K)
    {μ : ℝ} (hμ : μ ∈ g.pairing_map j) :
    ∑ i ∈ Finset.range g.K, c i * (g.pairing_map i).indicator 1 μ = c j := by
  rw [Finset.sum_eq_single j]
  · simp [hμ]
  · intro i _ hij
    have : μ ∉ g.pairing_map i := fun h => hij (g_fiber_injective h hμ)
    simp [this]
  · intro h
    exact absurd (Finset.mem_range.mpr hj) h

private theorem indicator_sum_vanishes_outside_support {R : Type*} [Semiring R] {g : Parameters} (c : ℕ → R) {μ : ℝ}
    (h : ∀ i < g.K, μ ∉ g.pairing_map i) :
    ∑ i ∈ Finset.range g.K, c i * (g.pairing_map i).indicator 1 μ = 0 :=
  Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

private theorem coefficient_threshold_nonneg (g : Parameters) (S : CoefficientData g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    0 ≤ coefficient_threshold_function g S hi s P i := by
  unfold coefficient_threshold_function
  split_ifs
  · exact le_min (mul_pos g.beta_pos_x (Real.exp_pos _)).le (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

private theorem weight_upper_bound_additive_combinatorics_sieve (g : Parameters) (S : CoefficientData g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    (S.f i : ℝ) * coefficient_threshold_function g S hi s P i ≤ s := by
  unfold coefficient_threshold_function
  split_ifs with h
  · have hf : (0 : ℝ) < S.f i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.2.1)
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hf.le).trans (le_of_eq (by field_simp))
  · simpa using hs

theorem constructed_object_properties_additive_combinatorics_sieve (n : ℕ) (g : Parameters) (P : Nat.Primes) (S : CoefficientData g) (hi : ℝ) (hf : ∀ i, S.f i ≤ n)
    {s scaled_power_matrix : ℝ} (hs : 0 ≤ s) (h_key_result_3 : s ≤ scaled_power_matrix) (k : ℕ) :
    decreasing_truncated_sequence_prop n (weighted_indicator_sum_additive_combinatorics_sieve g S hi s P scaled_power_matrix k) ∧ g.consistent_weighting (weighted_indicator_sum_additive_combinatorics_sieve g S hi s P scaled_power_matrix k) ∧
      ∀ m μ, weighted_indicator_sum_additive_combinatorics_sieve g S hi s P scaled_power_matrix k m μ ≤ 1 := by
  have h_sup_nonneg : 0 ≤ scaled_power_matrix := hs.trans h_key_result_3
  have hle : ∀ m μ, weighted_indicator_sum_additive_combinatorics_sieve g S hi s P scaled_power_matrix k m μ ≤ 1 := by
    intro m μ
    have h_deg : ∀ i, ((((S.f i - (m + k) : ℕ) : ℝ) * coefficient_threshold_function g S hi s P i / scaled_power_matrix).toNNReal) ≤ 1 := by
      intro i
      rw [Real.toNNReal_le_one]
      refine div_le_one_of_le₀ ?_ h_sup_nonneg
      have h1 : ((S.f i - (m + k) : ℕ) : ℝ) ≤ S.f i := by exact_mod_cast Nat.sub_le _ _
      calc ((S.f i - (m + k) : ℕ) : ℝ) * coefficient_threshold_function g S hi s P i
          ≤ S.f i * coefficient_threshold_function g S hi s P i :=
            mul_le_mul_of_nonneg_right h1 (coefficient_threshold_nonneg g S hi hs P i)
        _ ≤ s := weight_upper_bound_additive_combinatorics_sieve g S hi hs P i
        _ ≤ scaled_power_matrix := h_key_result_3
    unfold weighted_indicator_sum_additive_combinatorics_sieve
    by_cases h : ∃ j < g.K, μ ∈ g.pairing_map j
    · obtain ⟨j, hj, hμ⟩ := h
      rw [indicator_sum_selects_single_term (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * coefficient_threshold_function g S hi s P i / scaled_power_matrix).toNNReal))
        hj hμ]
      exact h_deg j
    · push Not at h
      rw [indicator_sum_vanishes_outside_support _ h]
      exact zero_le_one
  refine ⟨⟨fun m => ?_, ⟨1, hle⟩, fun m μ => ?_, fun m hm => ?_⟩, ⟨fun m i h_dim_extension μ hμ μ' hμ' => ?_, fun m μ h => ?_⟩, hle⟩
  · unfold weighted_indicator_sum_additive_combinatorics_sieve
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (measurable_const.indicator (by simp only [Parameters.pairing_map]; exact measurableSet_Ioc))
  · unfold weighted_indicator_sum_additive_combinatorics_sieve
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right ?_ h_sup_nonneg))
      (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (coefficient_threshold_nonneg g S hi hs P i)
    exact_mod_cast Nat.sub_le_sub_left (by omega) _
  · funext μ
    unfold weighted_indicator_sum_additive_combinatorics_sieve
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hf i
    rw [Nat.sub_eq_zero_of_le (by omega : S.f i ≤ m + k)]
    simp
  · unfold weighted_indicator_sum_additive_combinatorics_sieve
    rw [indicator_sum_selects_single_term (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * coefficient_threshold_function g S hi s P i / scaled_power_matrix).toNNReal))
        h_dim_extension hμ,
      indicator_sum_selects_single_term (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * coefficient_threshold_function g S hi s P i / scaled_power_matrix).toNNReal))
        h_dim_extension hμ']
  · unfold weighted_indicator_sum_additive_combinatorics_sieve
    exact indicator_sum_vanishes_outside_support _ h

theorem scaling_identity_additive_combinatorics_sieve (g : Parameters) (S : CoefficientData g) (hi : ℝ) (P : ℕ) {s scaled_power_matrix : ℝ} (hs : 0 ≤ s)
    (h_key_result_3 : 0 < scaled_power_matrix) (k m : ℕ) (μ : ℝ) :
    (s / scaled_power_matrix).toNNReal * weighted_indicator_sum_additive_combinatorics_sieve g S hi s P s k m μ = weighted_indicator_sum_additive_combinatorics_sieve g S hi s P scaled_power_matrix k m μ := by
  unfold weighted_indicator_sum_additive_combinatorics_sieve
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc]
  congr 1
  rcases hs.eq_or_lt with rfl | hs'
  · have h0 : coefficient_threshold_function g S hi 0 P i = 0 := by
      unfold coefficient_threshold_function
      split_ifs
      · simp [min_eq_right (mul_pos g.beta_pos_x (Real.exp_pos _)).le]
      · rfl
    simp [h0]
  · rw [← Real.toNNReal_mul (div_nonneg hs h_key_result_3.le)]
    congr 1
    field_simp

end additive_combinatorics_sieve
