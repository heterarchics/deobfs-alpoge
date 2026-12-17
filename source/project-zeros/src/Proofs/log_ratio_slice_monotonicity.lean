module

public import Proofs.slice_truncation_counting

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.log_ratio_step

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

def galois_action_shift (h η μ : ℝ) : ℤ := ⌈Real.log (μ / h) / η⌉ - 1

theorem log_ratio_step_bounds {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (galois_action_shift h η μ * η) < μ ∧ μ ≤ h * Real.exp ((galois_action_shift h η μ + 1) * η) := by
  have hc1 := Int.ceil_lt_add_one (Real.log (μ / h) / η)
  have norm_inv_two_complex_le_one := Int.le_ceil (Real.log (μ / h) / η)
  have obtain_component : 0 < μ / h := div_pos hμ hh
  unfold galois_action_shift
  push_cast
  constructor
  · have h1 : ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) * η < Real.log (μ / h) := by
      have := (lt_div_iff₀ hη).1 (by linarith : (⌈Real.log (μ / h) / η⌉ : ℝ) - 1 < Real.log (μ / h) / η)
      linarith
    have h2 := (Real.lt_log_iff_exp_lt obtain_component).1 h1
    rw [lt_div_iff₀ hh] at h2
    linarith
  · have h1 : Real.log (μ / h) ≤ ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) * η := by
      have := (div_le_iff₀ hη).1 norm_inv_two_complex_le_one
      linarith
    have h2 := (Real.log_le_iff_le_exp obtain_component).1 h1
    rw [div_le_iff₀ hh] at h2
    linarith

theorem floor_log_exp_unique {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) {K : ℤ} (h1 : h * Real.exp (K * η) < μ)
    (h2 : μ ≤ h * Real.exp ((K + 1) * η)) : galois_action_shift h η μ = K := by
  have hμ : 0 < μ := lt_of_le_of_lt (by positivity) h1
  have obtain_component : 0 < μ / h := div_pos hμ hh
  have l1 : (K : ℝ) * η < Real.log (μ / h) := by
    rw [Real.lt_log_iff_exp_lt obtain_component, lt_div_iff₀ hh]
    linarith
  have choice_q_H_pi_bound : Real.log (μ / h) ≤ ((K : ℝ) + 1) * η := by
    rw [Real.log_le_iff_le_exp obtain_component, div_le_iff₀ hh]
    linarith
  unfold galois_action_shift
  have : ⌈Real.log (μ / h) / η⌉ = K + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor
    · rw [lt_div_iff₀ hη]; linarith
    · rw [div_le_iff₀ hη]; linarith
  rw [this]
  ring

theorem slice_eq_eval_at_floor {P : grid_function_type} {h η μ : ℝ} {j : ℕ} (hμ : 0 < μ) : grid_function_type.iterative_join P h η j μ = P j (galois_action_shift h η μ) := by
  simp [grid_function_type.iterative_join, hμ, galois_action_shift]

theorem slice_index_lt_iff_all_one (g : ℕ → ℝ → ℝ≥0) (hanti : ∀ j' j μ, j' ≤ j → g j μ ≤ g j' μ) (hle : ∀ j μ, g j μ ≤ 1)
    {h η : ℝ} {m j : ℕ} (hj : j < m) (K : ℤ) :
    j < count_active_slices g h η m K ↔ ∀ μ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) → g j μ = 1 := by
  classical
  have h_equiv_2 : ∀ j' j'', j' ≤ j'' → (∀ μ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) → g j'' μ = 1) →
      ∀ μ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) → g j' μ = 1 := by
    intro j' j'' j_eq_j_prime hP μ h1 h2
    exact le_antisymm (hle j' μ) ((hP μ h1 h2).symm.le.trans (hanti j' j'' μ j_eq_j_prime))
  unfold count_active_slices
  constructor
  · intro hlt
    by_contra hP
    have hsub : ((Finset.range m).filter fun j'' =>
        ∀ μ : ℝ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) → g j'' μ = 1) ⊆ Finset.range j := by
      intro j'' h_coeff_congr
      simp only [Finset.mem_filter, Finset.mem_range] at h_coeff_congr ⊢
      by_contra independent_on_Z
      exact hP (h_equiv_2 j j'' (not_lt.1 independent_on_Z) h_coeff_congr.2)
    have := (Finset.card_le_card hsub).trans_eq (Finset.card_range j)
    omega
  · intro hP
    have hsub : Finset.range (j + 1) ⊆ ((Finset.range m).filter fun j'' =>
        ∀ μ : ℝ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) → g j'' μ = 1) := by
      intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_range] at hj' ⊢
      exact ⟨by omega, h_equiv_2 j' j (by omega) hP⟩
    have := (Finset.card_range (j + 1)).symm.le.trans (Finset.card_le_card hsub)
    omega

theorem filter_lt_lt_succ_card_le_two (x : ℝ) (D : ℕ) :
    ((Finset.range D).filter fun α : ℕ => (α : ℝ) < x ∧ x < α + 2).card ≤ 2 := by
  classical
  have hsub : ((Finset.range D).filter fun α : ℕ => (α : ℝ) < x ∧ x < α + 2) ⊆ Finset.Ico (⌈x⌉₊ - 2) ⌈x⌉₊ := by
    intro α hα
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hα ⊢
    have h1 : α < ⌈x⌉₊ := Nat.lt_ceil.2 hα.2.1
    have h2 : ⌈x⌉₊ ≤ α + 2 := Nat.ceil_le.2 (by push_cast; exact hα.2.2.le)
    omega
  calc _ ≤ (Finset.Ico (⌈x⌉₊ - 2) ⌈x⌉₊).card := Finset.card_le_card hsub
    _ = ⌈x⌉₊ - (⌈x⌉₊ - 2) := Nat.card_Ico _ _
    _ ≤ 2 := by omega

theorem slice_monotone_in_j {D : ℕ} {Θ : ℝ} (hΘ : 0 < Θ) {a : ℕ → ℝ → ℝ≥0} {j' j : ℕ} {μ : ℝ} (α : ℕ)
    (h : a j μ ≤ a j' μ) : slice D Θ a α j μ ≤ slice D Θ a α j' μ := by
  unfold slice
  refine min_le_min le_rfl (Real.toNNReal_le_toNNReal ?_)
  have : (a j μ : ℝ) ≤ a j' μ := by exact_mod_cast h
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left this hD
  have := div_le_div_of_nonneg_right this hΘ.le
  linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.log_ratio_step
