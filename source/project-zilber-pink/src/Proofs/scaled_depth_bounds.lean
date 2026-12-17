module
public import Proofs.weight_function_sieve_bounds
public import Proofs.sieve_disjointness_threshold
public import Proofs.sieve_weight_positivity
public import Proofs.threshold_count_depth_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.scaled_depth_weight_intervals

open additive_combinatorics_sieve.CoefficientData additive_combinatorics_sieve.sieve_disjointness_and_threshold_equivalence
open scoped NNReal

section
variable {κ : ℕ} {ω : prime_weight_structure} {g : Parameters} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA commuting_subalgebra_def : ℕ → ℕ}


theorem positive_for_large_m (hm : 12 ≤ m) : 0 < six_log_four_b_plus_one (m_div_four_minus_one m) := by
  unfold six_log_four_b_plus_one
  have h1 : (12 : ℝ) ≤ four_times_b_plus_one (m_div_four_minus_one m) := by
    have : 12 ≤ four_times_b_plus_one (m_div_four_minus_one m) := by unfold four_times_b_plus_one m_div_four_minus_one; omega
    exact_mod_cast this
  have := Real.log_pos (by linarith : (1 : ℝ) < four_times_b_plus_one (m_div_four_minus_one m))
  linarith

theorem m_div_four_minus_one_at_least_two (hm : 12 ≤ m) : 2 ≤ m_div_four_minus_one m := by
  unfold m_div_four_minus_one; omega

theorem upper_bound_on_composition (hm : 12 ≤ m) : four_times_b_plus_one (m_div_four_minus_one m) ≤ m := by
  unfold four_times_b_plus_one m_div_four_minus_one; omega

theorem scaled_depth_param_nonneg (hm : 12 ≤ m) (A a : ℕ) : 0 ≤ scaled_depth_param (m_div_four_minus_one m) A a := by
  unfold scaled_depth_param
  have : 0 ≤ six_log_four_b_plus_one (m_div_four_minus_one m) := (positive_for_large_m hm).le
  positivity

theorem monotone_in_last_arg (hm : 12 ≤ m) (A a : ℕ) :
    scaled_depth_param (m_div_four_minus_one m) A a ≤ scaled_depth_param (m_div_four_minus_one m) A (a + 1) := by
  unfold scaled_depth_param
  have : 0 ≤ six_log_four_b_plus_one (m_div_four_minus_one m) := (positive_for_large_m hm).le
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ this
  exact_mod_cast Nat.le_succ a

theorem exists_interval_containing_mu {μ : ℝ} {n : ℕ} (h0 : g.β < μ) (hn : μ ≤ g.β * Real.exp (n * g.η)) :
    ∃ i < n, μ ∈ g.scaled_indicator i := by
  classical
  have hex : ∃ j : ℕ, μ ≤ g.β * Real.exp (j * g.η) := ⟨n, hn⟩
  have hj : μ ≤ g.β * Real.exp ((Nat.find hex : ℕ) * g.η) := Nat.find_spec hex
  have hjn : Nat.find hex ≤ n := Nat.find_min' hex hn
  have exists_orthogonal_nilpotent_element : ∀ i, i < Nat.find hex → ¬ μ ≤ g.β * Real.exp (i * g.η) := fun i hi => Nat.find_min hex hi
  generalize Nat.find hex = j at hj hjn exists_orthogonal_nilpotent_element
  cases j with
  | zero =>
    simp at hj
    linarith
  | succ i =>
    refine ⟨i, by omega, lt_of_not_ge (exists_orthogonal_nilpotent_element i (Nat.lt_succ_self i)), ?_⟩
    have e : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    rw [e] at hj
    exact hj

theorem at_zero_scaled_depth_weight_intervals (A b : ℕ) : orbit_set_def A b 0 = 0 := by
  unfold orbit_set_def
  rw [mul_zero, zero_sub, max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg _)), min_eq_right zero_le_one]

theorem at_zero_dim (γ : ℝ → ℝ≥0) (d : ℕ) (μ : ℝ) :
    zero_or_gamma_selector γ d μ = if d = 0 then γ μ else 0 := by
  unfold zero_or_gamma_selector
  split_ifs <;> rfl

theorem below_threshold {B A a : ℕ} (hA : 0 < A) (sym_implies : 0 < six_log_four_b_plus_one B) {x : ℝ}
    (hx : x ≤ scaled_depth_param B A a) : orbit_set_def A a (x / six_log_four_b_plus_one B) = 0 := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  unfold scaled_depth_param at hx
  have h1 := (le_div_iff₀ hA').mp hx
  have h2 : (A : ℝ) * (x / six_log_four_b_plus_one B) ≤ a := by
    rw [mul_div_assoc', div_le_iff₀ sym_implies]
    linarith
  unfold orbit_set_def
  rw [max_eq_right (by linarith), min_eq_right zero_le_one]

theorem above_threshold {B A a : ℕ} (hA : 0 < A) (sym_implies : 0 < six_log_four_b_plus_one B) {x : ℝ}
    (hx : scaled_depth_param B A (a + 1) ≤ x) : orbit_set_def A a (x / six_log_four_b_plus_one B) = 1 := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  unfold scaled_depth_param at hx
  push_cast at hx
  have h1 := (div_le_iff₀ hA').mp hx
  have h2 : (a : ℝ) + 1 ≤ (A : ℝ) * (x / six_log_four_b_plus_one B) := by
    rw [mul_div_assoc', le_div_iff₀ sym_implies]
    linarith
  unfold orbit_set_def
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]

theorem threshold_equivalence {B : ℕ} (hB : 2 ≤ B) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) {d : ℕ}
    (hd : 1 ≤ d) : d < count_above_threshold_depth_threshold_counting B c y ↔ c < weighted_log_sum_definition B y d := by
  constructor
  · intro h'
    exact threshold_implication_reverse hd (lt_of_lt_of_le h' (le_max_right _ _))
  · intro h'
    have := threshold_implication_forward hB hc hy h'
    unfold threshold_time at this
    omega

theorem equiv_scaled_depth_weight_intervals {B : ℕ} {c y : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    d < threshold_time B c y ↔ d < count_above_threshold_depth_threshold_counting B c y := by
  unfold threshold_time
  omega

theorem mu_not_in_interval_below_beta {i : ℕ} {μ : ℝ} (hμ : μ ≤ g.β) : μ ∉ g.scaled_indicator i := by
  intro hm
  have h1 : g.β ≤ g.β * Real.exp (i * g.η) :=
    le_mul_of_one_le_right g.beta_pos_x.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i) g.h_eta_pos_3.le))
  linarith [hm.1]

theorem mu_not_in_interval_above_exp {n i : ℕ} {μ : ℝ} (hi : i < n) (hμ : g.β * Real.exp (n * g.η) < μ) :
    μ ∉ g.scaled_indicator i := by
  intro hm
  have opaque_X_property_from_group_data : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hi
  have h1 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (n * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right opaque_X_property_from_group_data g.h_eta_pos_3.le))
      g.beta_pos_x.le
  linarith [hm.2]

theorem in_interval_case (t : flat_sequence g L) {n i₀ d : ℕ} {μ : ℝ} (hmem : μ ∈ g.scaled_indicator i₀)
    (hi : i₀ < n) : t.truncated_indicator_sum n d μ = if d < t.min_remainder i₀ then 1 else 0 := by
  unfold flat_sequence.truncated_indicator_sum
  rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_range.mpr hi)]
  · split_ifs
    · exact Set.indicator_of_mem hmem _
    · rfl
  · intro j _ hj
    split_ifs
    · exact Set.indicator_of_notMem (fun h' => hj (sieve_levels_disjoint h' hmem)) _
    · rfl

theorem outside_all_intervals (t : flat_sequence g L) {n d : ℕ} {μ : ℝ} (h' : ∀ i < n, μ ∉ g.scaled_indicator i) :
    t.truncated_indicator_sum n d μ = 0 := by
  unfold flat_sequence.truncated_indicator_sum
  apply Finset.sum_eq_zero
  intro i hi
  split_ifs
  · exact Set.indicator_of_notMem (h' i (Finset.mem_range.mp hi)) _
  · rfl

theorem upper_bound_scaled_depth_weight_intervals (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd)
    (hT : tiling_hypotheses g L m (2 ^ h) k wd r iA commuting_subalgebra_def) {α : ℕ} (hα : α < 2 ^ h) {i : ℕ} (hi : L ≤ i) :
    commuting_subalgebra_def α ≤ i + L := by
  by_contra hc
  push Not at hc
  have hr := hT.mem_ultraproduct_valuation_ring_iff α hα
  have h_wd_eq := hT.positivity_entropy_determinant_bounds
  have hβ := g.beta_pos_x
  have h1 : Real.exp (L * g.η) ≤ Real.exp (i * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) g.h_eta_pos_3.le)
  have h2 : Real.exp ((i + L : ℕ) * g.η) ≤ Real.exp (commuting_subalgebra_def α * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hc.le) g.h_eta_pos_3.le)
  rw [show ((i + L : ℕ) : ℝ) * g.η = i * g.η + L * g.η by push_cast; ring, Real.exp_add] at h2
  have boolean_component_weight := hR.wd_bound
  unfold Parameters.exponential_eta Parameters.beta_times_exponential Parameters.exponential_eta at boolean_component_weight
  have htop := hT.top_eq α hα
  have hA1 : g.β * (Real.exp (L * g.η) * Real.exp (L * g.η)) ≤
      g.β * (Real.exp (i * g.η) * Real.exp (L * g.η)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hβ.le
  have hA2 := mul_le_mul_of_nonneg_left h2 hβ.le
  have hpos : 0 < (m : ℝ) ^ 2 * wd := by
    have : (0 : ℝ) < m := by have := hT.m_ge; exact_mod_cast (by omega : 0 < m)
    positivity
  have coeff_map_3 : r α * ((m : ℝ) ^ 2 * wd) ≤ 2 * ((m : ℝ) ^ 2 * wd) := mul_le_mul_of_nonneg_right hr.2 hpos.le
  nlinarith

theorem count_vanishes_below_threshold (hT : tiling_hypotheses g L m (2 ^ h) k wd r iA commuting_subalgebra_def) {α : ℕ}
    (hα : α < 2 ^ h) {μ : ℝ} (hμ : g.β * Real.exp (iA α * g.η) < μ) (d : ℕ) :
    sieve_sum_expression m k wd (r α) μ d = 0 := by
  have hr := hT.mem_ultraproduct_valuation_ring_iff α hα
  have h_wd_eq := hT.positivity_entropy_determinant_bounds
  have hr0 : 0 < r α := by linarith [hr.1]
  have hW : (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) ≤ m := by exact_mod_cast upper_bound_on_composition hT.m_ge
  have eval2_homogeneous_scaling_compatible_embedding_lifting : (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) / 3 ≤ μ / (r α * wd) := by
    rw [le_div_iff₀ (mul_pos hr0 h_wd_eq)]
    have e1 : r α * wd ≤ 2 * wd := mul_le_mul_of_nonneg_right hr.2 h_wd_eq.le
    have e2 := hT.low_bound_le_K_component α hα
    calc (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) / 3 * (r α * wd) ≤ (m : ℝ) / 3 * (2 * wd) :=
          mul_le_mul (by linarith) e1 (by positivity) (by positivity)
      _ = 2 * (m * wd) / 3 := by ring
      _ ≤ μ := by linarith
  apply le_antisymm _ (sieve_sum_expression_nonneg _ _ _ _ _ _)
  exact (sieve_sum_bounded_by_rescaled_weighted_log_sum m k h_wd_eq hr0 μ d).trans (vanishes_above_threshold_depth_threshold_counting eval2_homogeneous_scaling_compatible_embedding_lifting d).le

theorem coefficient_low_range (hT : tiling_hypotheses g L m (2 ^ h) k wd r iA commuting_subalgebra_def) {α a : ℕ} (hα : α < 2 ^ h)
    {i : ℕ} (hi : i < L) (htop : commuting_subalgebra_def α ≤ i + L) :
    (make_tile hT α a hα).min_remainder i = composite_parameter_function m (2 ^ h) k a := by
  show tile_count_sequence g L m (2 ^ h) k wd (r α) (commuting_subalgebra_def α) a i - tile_count_sequence g L m (2 ^ h) k wd (r α) (commuting_subalgebra_def α) a (i + L) = _
  unfold tile_count_sequence
  rw [if_pos hi, if_neg (show ¬ (i + L < L) by omega), if_neg (show ¬ (i + L < commuting_subalgebra_def α) by omega), Nat.sub_zero]

theorem coefficient_high_range (hT : tiling_hypotheses g L m (2 ^ h) k wd r iA commuting_subalgebra_def) {α a : ℕ} (hα : α < 2 ^ h)
    {i : ℕ} (h_one_le_pow_10 : L ≤ i) (hi : i < commuting_subalgebra_def α) (htop : commuting_subalgebra_def α ≤ i + L) :
    (make_tile hT α a hα).min_remainder i =
      threshold_time (m_div_four_minus_one m) (scaled_depth_param (m_div_four_minus_one m) (2 ^ h) (a + 1)) (g.β * Real.exp (i * g.η) / (r α * wd)) := by
  show tile_count_sequence g L m (2 ^ h) k wd (r α) (commuting_subalgebra_def α) a i - tile_count_sequence g L m (2 ^ h) k wd (r α) (commuting_subalgebra_def α) a (i + L) = _
  unfold tile_count_sequence
  rw [if_neg (show ¬ (i < L) by omega), if_pos hi, if_neg (show ¬ (i + L < L) by omega),
    if_neg (show ¬ (i + L < commuting_subalgebra_def α) by omega), Nat.sub_zero]

end

end additive_combinatorics_sieve.scaled_depth_weight_intervals
