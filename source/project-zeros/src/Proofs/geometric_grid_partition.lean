module

public import Proofs.grid_weighted_sums
public import Proofs.additive_combinatorics_sieve_11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence

open additive_combinatorics_sieve

def geometric_grid_config {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50) (k₀ k₁ : ℤ) : Parameters :=
  ⟨h * Real.exp (k₀ * η), η, (k₁ - k₀).toNat, by positivity, hη, eta_bound⟩

theorem exp_interval_membership_iff {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50) (k₀ k₁ : ℤ) (i : ℕ) (μ : ℝ) :
    μ ∈ (geometric_grid_config hh hη eta_bound k₀ k₁).pairing_map i ↔ 0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 = k₀ + i := by
  simp only [Parameters.pairing_map, geometric_grid_config, Set.mem_Ioc]
  have e1 : h * Real.exp (k₀ * η) * Real.exp (i * η) = h * Real.exp (((k₀ + i : ℤ) : ℝ) * η) := by
    rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
  have e2 : h * Real.exp (k₀ * η) * Real.exp ((i + 1) * η) =
      h * Real.exp ((((k₀ + i : ℤ) : ℝ) + 1) * η) := by
    rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
  rw [e1, e2, sub_eq_iff_eq_add, Int.ceil_eq_iff]
  constructor
  · rintro ⟨hl, hr⟩
    have hμ : 0 < μ := lt_trans (by positivity) hl
    refine ⟨hμ, ?_, ?_⟩
    · have := Real.log_lt_log (by positivity) hl
      rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      rw [Real.log_div hμ.ne' hh.ne', lt_div_iff₀ hη]
      push_cast at this ⊢
      linarith
    · have := Real.log_le_log hμ hr
      rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      rw [Real.log_div hμ.ne' hh.ne', div_le_iff₀ hη]
      push_cast at this ⊢
      linarith
  · rintro ⟨hμ, hl, hr⟩
    rw [Real.log_div hμ.ne' hh.ne', lt_div_iff₀ hη] at hl
    rw [Real.log_div hμ.ne' hh.ne', div_le_iff₀ hη] at hr
    push_cast at hl hr
    constructor
    · rw [← Real.exp_log hμ, ← Real.exp_log hh, ← Real.exp_add]
      exact Real.exp_lt_exp.2 (by push_cast; linarith)
    · rw [← Real.exp_log hμ, ← Real.exp_log hh, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by push_cast; linarith)

theorem partition_grid_properties (P : grid_function_type) {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (eta_bound : η ≤ 1 / 50) :
    decreasing_truncated_sequence_prop m (P.iterative_join h η) ∧ (∀ j μ, P.iterative_join h η j μ ≤ 1) ∧
      (geometric_grid_config hh hη eta_bound k₀ k₁).consistent_weighting (P.iterative_join h η) ∧
      ∀ j μ, P.iterative_join h η j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + (geometric_grid_config hh hη eta_bound k₀ k₁).K),
        μ ∈ (geometric_grid_config hh hη eta_bound k₀ k₁).pairing_map i := by
  obtain ⟨hanti, hle, house_zero_eq_zero_house_function_and_theta_polynomials, hsupp⟩ := hP
  have hsup : ∀ j μ, P.iterative_join h η j μ ≠ 0 → ∃ i < (geometric_grid_config hh hη eta_bound k₀ k₁).K,
      μ ∈ (geometric_grid_config hh hη eta_bound k₀ k₁).pairing_map i := by
    intro j μ kernel_nonzero_2
    unfold grid_function_type.iterative_join at kernel_nonzero_2
    split_ifs at kernel_nonzero_2 with hμ
    · obtain ⟨transition_matrix_existence, from_membership⟩ := hsupp j _ kernel_nonzero_2
      refine ⟨(⌈Real.log (μ / h) / η⌉ - 1 - k₀).toNat, ?_, ?_⟩
      · show _ < (k₁ - k₀).toNat
        omega
      · rw [exp_interval_membership_iff]
        exact ⟨hμ, by omega⟩
    · exact absurd rfl kernel_nonzero_2
  have padic_val_bound : ∀ j μ, P.iterative_join h η j μ ≤ 1 := by
    intro j μ
    unfold grid_function_type.iterative_join
    split_ifs
    · exact hle _ _
    · exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, padic_val_bound⟩, fun j μ => ?_, fun j hj => ?_⟩, padic_val_bound, ⟨?_, ?_⟩, ?_⟩
  · have hc : Measurable fun μ : ℝ => ⌈Real.log (μ / h) / η⌉ :=
      Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)
    unfold grid_function_type.iterative_join
    exact Measurable.ite measurableSet_Ioi ((measurable_of_countable fun k : ℤ => P j (k - 1)).comp hc)
      measurable_const
  · unfold grid_function_type.iterative_join
    split_ifs
    · exact hanti _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold grid_function_type.iterative_join
    split_ifs
    · exact house_zero_eq_zero_house_function_and_theta_polynomials _ _ hj
    · rfl
  · intro j i _ μ hμ μ' hμ'
    rw [exp_interval_membership_iff] at hμ hμ'
    unfold grid_function_type.iterative_join
    rw [if_pos hμ.1, if_pos hμ'.1, hμ.2, hμ'.2]
  · intro j μ hoff
    by_contra kernel_nonzero_2
    obtain ⟨i, hi, hμ⟩ := hsup j μ kernel_nonzero_2
    exact hoff i hi hμ
  · intro j μ kernel_nonzero_2
    obtain ⟨i, hi, hμ⟩ := hsup j μ kernel_nonzero_2
    exact ⟨i, Finset.mem_Ico.2 ⟨Nat.zero_le _, by simpa using hi⟩, hμ⟩

end spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence
