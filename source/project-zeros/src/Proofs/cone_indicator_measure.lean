module
public import Proofs.zmod_tuple_bijections
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.weighted_indicator_integral
public import Proofs.truncation_modular_lift_params

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.cone_indicator_truncation

open additive_combinatorics_sieve additive_combinatorics_sieve.weighted_indicator_integral

abbrev cone_indicator_sum (g : Parameters) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  additive_combinatorics_sieve.Cone.truncate_at_j n fun μ => ∑ i ∈ Finset.range g.K, (g.pairing_map i).indicator 1 μ

theorem indicator_sum_cast_eq (g : Parameters) (μ : ℝ) :
    ((∑ i ∈ Finset.range g.K, (g.pairing_map i).indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) = weighted_indicator_sum_weighted_indicator_integral g (fun _ => 1) μ := by
  unfold weighted_indicator_sum_weighted_indicator_integral
  rw [NNReal.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nnreal_indicator_coeq, one_mul]

theorem indicator_sum_idempotent (g : Parameters) (μ : ℝ) :
    weighted_indicator_sum_weighted_indicator_integral g (fun _ => 1) μ * weighted_indicator_sum_weighted_indicator_integral g (fun _ => 1) μ = weighted_indicator_sum_weighted_indicator_integral g (fun _ => 1) μ := by
  unfold weighted_indicator_sum_weighted_indicator_integral
  by_cases h : ∃ j ∈ Finset.range g.K, μ ∈ g.pairing_map j
  · obtain ⟨j, hj, hμ⟩ := h
    have h1 : ∑ i ∈ Finset.range g.K, (1 : ℝ) * (g.pairing_map i).indicator 1 μ = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [hμ]
      · intro i _ hij
        have : μ ∉ g.pairing_map i := Set.disjoint_left.1 (disjoint_intervals g (Ne.symm hij)) hμ
        simp [this]
      · intro hj'; exact absurd hj hj'
    rw [h1]; ring
  · push_neg at h
    have h0 : ∑ i ∈ Finset.range g.K, (1 : ℝ) * (g.pairing_map i).indicator 1 μ = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [h i hi]
    rw [h0]; ring

theorem cone_measure_eq_K_eta (g : Parameters) (n : ℕ) :
    weighted_integral_sum_additive_combinatorics_sieve n (cone_indicator_sum g n) (cone_indicator_sum g n) = n * (g.K * g.η) := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  have h : ∀ m ∈ Finset.range n,
      ∫ μ in Set.Ioi (0 : ℝ), ((cone_indicator_sum g n m μ : ℝ≥0) : ℝ) * cone_indicator_sum g n m μ / μ = g.K * g.η := by
    intro m hm
    have hm' : m < n := Finset.mem_range.1 hm
    have e : (fun μ => ((cone_indicator_sum g n m μ : ℝ≥0) : ℝ) * cone_indicator_sum g n m μ / μ) =
        fun μ => weighted_indicator_sum_weighted_indicator_integral g (fun _ => 1) μ / μ := by
      funext μ
      simp only [cone_indicator_sum, additive_combinatorics_sieve.Cone.truncate_at_j, if_pos hm']
      rw [indicator_sum_cast_eq, indicator_sum_idempotent]
    rw [e, weighted_sum_integral_formula_weighted_indicator_integral]
    simp [mul_comm]
  rw [Finset.sum_congr rfl h]
  simp

theorem cone_volume_eq_K_eta (g : Parameters) (n : ℕ) : single_weight_integral_sum n (cone_indicator_sum g n) = n * (g.K * g.η) := by
  unfold single_weight_integral_sum
  have h : ∀ m ∈ Finset.range n,
      ∫ μ in Set.Ioi (0 : ℝ), ((cone_indicator_sum g n m μ : ℝ≥0) : ℝ) / μ = g.K * g.η := by
    intro m hm
    have hm' : m < n := Finset.mem_range.1 hm
    have e : (fun μ => ((cone_indicator_sum g n m μ : ℝ≥0) : ℝ) / μ) = fun μ => weighted_indicator_sum_weighted_indicator_integral g (fun _ => 1) μ / μ := by
      funext μ
      simp only [cone_indicator_sum, additive_combinatorics_sieve.Cone.truncate_at_j, if_pos hm']
      rw [indicator_sum_cast_eq]
    rw [e, weighted_sum_integral_formula_weighted_indicator_integral]
    simp [mul_comm]
  rw [Finset.sum_congr rfl h]
  simp

def constant_trunc_def (g : Parameters) (n : ℕ) : flat_sequence g g.K where
  amf_construction := fun i => if i < g.K then n else 0
  anti := by
    intro i j hij
    try dsimp only
    split_ifs <;> omega
  flat := by
    intro i hi
    try dsimp only
    split_ifs <;> omega
  zero := by
    intro i hi
    try dsimp only
    rw [if_neg (by omega)]

theorem trunc_length_le_n (g : Parameters) (n : ℕ) : (constant_trunc_def g n).n ≤ n := by
  unfold flat_sequence.n constant_trunc_def
  try dsimp only
  split_ifs <;> omega

theorem trunc_entry_eq_n (g : Parameters) (n : ℕ) {i : ℕ} (hi : i < g.K) :
    ((constant_trunc_def g n).trunc (constant_trunc_def g n).n).f i = n := by
  have hK : 0 < g.K := by omega
  show min (if i < g.K then n else 0) (if 0 < g.K then n else 0) -
    min (if i + g.K < g.K then n else 0) (if 0 < g.K then n else 0) = n
  rw [if_pos hi, if_pos hK, if_neg (by omega)]
  simp

theorem trunc_eq_cone (g : Parameters) (n : ℕ) :
    ((constant_trunc_def g n).trunc (constant_trunc_def g n).n).iterative_join = cone_indicator_sum g n := by
  funext m μ
  rw [show ((constant_trunc_def g n).trunc (constant_trunc_def g n).n).iterative_join m μ = ∑ i ∈ Finset.range g.K,
      if m < ((constant_trunc_def g n).trunc (constant_trunc_def g n).n).f i then 1 * (g.pairing_map i).indicator 1 μ else 0 from rfl]
  by_cases hmn : m < n
  · simp only [cone_indicator_sum, additive_combinatorics_sieve.Cone.truncate_at_j, if_pos hmn]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [trunc_entry_eq_n g n (Finset.mem_range.1 hi), if_pos hmn, one_mul]
  · simp only [cone_indicator_sum, additive_combinatorics_sieve.Cone.truncate_at_j, if_neg hmn, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [trunc_entry_eq_n g n (Finset.mem_range.1 hi), if_neg hmn]

end spectral_character_approximation.Filter.cone_indicator_truncation
