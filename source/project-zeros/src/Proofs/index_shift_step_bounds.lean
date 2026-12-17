module

public import Proofs.gauss_sum_moment_function
public import Proofs.probabilistic_independence_bounds_5
import Proofs.cone_approximation_bounds_3
import Proofs.cone_decomposition_validity
import Proofs.cone_construction_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.truncation_cone_approximation.index_shift_step_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.truncation_cone_approximation

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem explicit_formula_index_shift_step_bounds (k' : ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    index_shift_operator r k' (shifted_threshold_coefficient r (r - k') k' f) i j μ =
      if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then ((5 * r - k' + (r - i - j) : ℕ) : ℝ≥0) else 0 := by
  have hi := i.isLt
  simp only [index_shift_operator, shifted_threshold_coefficient]
  by_cases h1 : k' ≤ (i : ℕ)
  · rw [dif_pos ⟨h1, by omega⟩]
    have h3 : r - k' - ((i : ℕ) - k') - j = r - i - j := by omega
    simp only [h3, h1, true_and]
  · rw [dif_neg (fun h => h1 h.1)]
    simp [h1]

private theorem vanishes_outside_support_index_shift_step_bounds {i : Fin (r + 1)} {j : ℕ} {μ : ℝ}
    (h : ∀ k' ≤ k, ¬ (k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ)) : sup_over_shifted_coefficients r k f i j μ = 0 := by
  refine le_antisymm (Finset.sup_le fun k' hk' => ?_) (zero_le)
  rw [explicit_formula_index_shift_step_bounds, if_neg (h k' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk')))]

private theorem dominated_by {k' : ℕ} (hk' : k' ≤ k) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    index_shift_operator r k' (shifted_threshold_coefficient r (r - k') k' f) i j μ ≤ sup_over_shifted_coefficients r k f i j μ :=
  Finset.le_sup (f := fun k' => index_shift_operator r k' (shifted_threshold_coefficient r (r - k') k' f) i j μ)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk'))

private def threshold_time (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (μ : ℝ) : ℝ≥0 :=
  if k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ f μ + k then ((5 * r - (k + 1) + (r - i - (f μ + k - i)) : ℕ) : ℝ≥0) else 0

private theorem min_max_bound_step_k (hk : k < r) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (index_shift_operator r (k + 1) (shifted_threshold_coefficient r (r - (k + 1)) (k + 1) f) i j μ ≤ threshold_time r k f i μ ∨
        index_shift_operator r (k + 1) (shifted_threshold_coefficient r (r - (k + 1)) (k + 1) f) i j μ ≤ sup_over_shifted_coefficients r k f i j μ) ∧
      (sup_over_shifted_coefficients r k f i j μ ≤ index_shift_operator r (k + 1) (shifted_threshold_coefficient r (r - (k + 1)) (k + 1) f) i j μ ∨
        threshold_time r k f i μ ≤ index_shift_operator r (k + 1) (shifted_threshold_coefficient r (r - (k + 1)) (k + 1) f) i j μ) := by
  have hi := i.isLt
  rw [explicit_formula_index_shift_step_bounds]
  unfold threshold_time
  by_cases height_bound_bilinear : k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ f μ + k
  · rw [if_pos height_bound_bilinear]
    rcases lt_trichotomy j (f μ + k - i) with hj | hj | hj
    · rw [if_pos (by omega)]
      refine ⟨Or.inr ?_, Or.inr (Nat.cast_le.2 (by omega))⟩
      refine le_trans ?_ (dominated_by (k' := (i : ℕ) + j + 1 - f μ) (by omega) i j μ)
      rw [explicit_formula_index_shift_step_bounds, if_pos (by omega)]
      exact Nat.cast_le.2 (by omega)
    · subst hj
      rw [if_pos (by omega), vanishes_outside_support_index_shift_step_bounds (fun k' hk' => by omega)]
      exact ⟨Or.inl le_rfl, Or.inl (zero_le)⟩
    · rw [if_neg (by omega), vanishes_outside_support_index_shift_step_bounds (fun k' hk' => by omega)]
      exact ⟨Or.inr le_rfl, Or.inl le_rfl⟩
  · rw [if_neg height_bound_bilinear, if_neg (by omega)]
    exact ⟨Or.inl le_rfl, Or.inr le_rfl⟩

theorem exists_measurable_correction (hf : bounded_support_function p n ϖ f) {k : ℕ} (hk : k < r) :
    ∃ c : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, Measurable (c i)) ∧
      (∀ i j, ∀ μ ∈ open_interval_one_to_p p, index_shift_operator r (k + 1) (shifted_threshold_coefficient r (r - (k + 1)) (k + 1) f) i j μ - c i μ ≤
        sup_over_shifted_coefficients r k f i j μ - c i μ) ∧
      ∀ i j, ∀ μ ∈ open_interval_one_to_p p, min (sup_over_shifted_coefficients r k f i j μ) (c i μ) ≤
        min (index_shift_operator r (k + 1) (shifted_threshold_coefficient r (r - (k + 1)) (k + 1) f) i j μ) (c i μ) := by
  refine ⟨threshold_time r k f, fun i => ?_, fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ => if k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ t + k then
      ((5 * r - (k + 1) + (r - i - (t + k - i)) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · rcases (min_max_bound_step_k hk i j μ).1 with h | h
    · rw [tsub_eq_zero_of_le h]
      exact zero_le
    · exact tsub_le_tsub_right h _
  · rcases (min_max_bound_step_k hk i j μ).2 with h | h
    · exact min_le_min_right _ h
    · exact le_min (min_le_right _ _ |>.trans h) (min_le_right _ _)

end spectral_character_approximation.truncation_cone_approximation.index_shift_step_bounds
