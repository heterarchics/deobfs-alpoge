module

public import Proofs.grid_weighted_sums
public import Proofs.additive_combinatorics_sieve_11
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

namespace step_function_decomposition

theorem ceil_log_characterization {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) (k : ℤ) :
    ⌈Real.log (μ / h) / η⌉ - 1 = k ↔ h * Real.exp (k * η) < μ ∧ μ ≤ h * Real.exp ((k + 1) * η) := by
  have obtain_component : 0 < μ / h := div_pos hμ hh
  rw [sub_eq_iff_eq_add, Int.ceil_eq_iff]
  push_cast
  rw [add_sub_cancel_right, lt_div_iff₀ hη, div_le_iff₀ hη, Real.lt_log_iff_exp_lt obtain_component,
    Real.log_le_iff_le_exp obtain_component, lt_div_iff₀ hh, div_le_iff₀ hh, mul_comm (Real.exp _) h,
    mul_comm (Real.exp _) h]

theorem step_function_as_sum_of_indicators {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) {h η : ℝ} (hh : 0 < h)
    (hη : 0 < η) (j : ℕ) :
    (fun μ => (P.iterative_join h η j μ : ℝ)) = fun μ => ∑ k ∈ Finset.Ico k₀ k₁,
      (Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))).indicator (fun _ => (P j k : ℝ)) μ := by
  funext μ
  by_cases hμ : 0 < μ
  · simp only [grid_function_type.iterative_join, hμ, if_true]
    set k' := ⌈Real.log (μ / h) / η⌉ - 1 with hk'
    have hmem : ∀ k : ℤ, μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) ↔ k = k' := by
      intro k
      rw [Set.mem_Ioc, ← ceil_log_characterization hh hη hμ k, hk', eq_comm]
    rw [Finset.sum_eq_single k']
    · rw [Set.indicator_of_mem ((hmem k').2 rfl)]
    · intro k _ hk
      rw [Set.indicator_of_notMem fun h' => hk ((hmem k).1 h')]
    · intro hk
      rw [Set.indicator_of_mem ((hmem k').2 rfl)]
      by_contra kernel_nonzero_2
      have h0 : P j k' ≠ 0 := fun h0 => kernel_nonzero_2 (by rw [h0]; rfl)
      obtain ⟨ha, hb⟩ := hP.2.2.2 j k' h0
      exact hk (Finset.mem_Ico.2 ⟨ha, hb⟩)
  · simp only [grid_function_type.iterative_join, hμ, if_false, NNReal.coe_zero]
    refine (Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem ?_ _).symm
    intro hmem
    have hpos : 0 < h * Real.exp (k * η) := mul_pos hh (Real.exp_pos _)
    exact hμ (hpos.trans hmem.1)

end step_function_decomposition

namespace grid_function_type

def shift (P : grid_function_type) (s : ℤ) : grid_function_type := fun j k => P j (k - s)

theorem S_is {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (h η : ℝ) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop m (P.iterative_join h η) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (measurable_of_countable (P j)).comp
      ((((Real.measurable_log.comp (measurable_id.div_const h)).div_const η).ceil).sub_const 1)
  · unfold iterative_join
    split_ifs
    · exact hP.2.1 j _
    · exact zero_le_one
  · unfold iterative_join
    split_ifs
    · exact hP.1 _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold iterative_join
    split_ifs
    · exact hP.2.2.1 j _ hj
    · rfl

theorem evaluation_bound_under_condition {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (g : additive_combinatorics_sieve.Parameters) (h0 : 0 ≤ k₀)
    (h1 : k₁ ≤ g.K) : g.consistent_weighting (P.iterative_join g.β g.η) := by
  have bound_second : ∀ (i : ℕ) (μ : ℝ), μ ∈ g.pairing_map i →
      0 < μ ∧ ⌈Real.log (μ / g.β) / g.η⌉ - 1 = (i : ℤ) := by
    intro i μ hμ
    have hpos : 0 < μ := (mul_pos g.beta_pos_x (Real.exp_pos _)).trans hμ.1
    refine ⟨hpos, (step_function_decomposition.ceil_log_characterization g.beta_pos_x g.h_eta_pos_4 hpos i).2 ?_⟩
    push_cast
    exact hμ
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · obtain ⟨p, e⟩ := bound_second i μ hμ
    obtain ⟨p', e'⟩ := bound_second i μ' hμ'
    simp only [iterative_join, p, p', if_true, e, e']
  · unfold iterative_join
    split_ifs with hpos
    · by_contra kernel_nonzero_2
      set k := ⌈Real.log (μ / g.β) / g.η⌉ - 1 with hk
      obtain ⟨ha, hb⟩ := hP.2.2.2 j k kernel_nonzero_2
      have transition_matrix_existence : 0 ≤ k := h0.trans ha
      refine hμ k.toNat ?_ ?_
      · have : (k.toNat : ℤ) < g.K := by rw [Int.toNat_of_nonneg transition_matrix_existence]; exact hb.trans_le h1
        exact_mod_cast this
      · have hc : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg transition_matrix_existence
        unfold additive_combinatorics_sieve.Parameters.pairing_map
        rw [hc]
        exact (step_function_decomposition.ceil_log_characterization g.beta_pos_x g.h_eta_pos_4     hpos k).1 hk.symm
    · rfl

theorem evaluation_shift_commutes (P : grid_function_type) {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (s : ℤ) :
    P.iterative_join (h * Real.exp (s * η)) η = (P.shift s).iterative_join h η := by
  funext j μ
  unfold iterative_join shift
  split_ifs with hμ
  · congr 1
    have hl : Real.log (μ / (h * Real.exp (s * η))) / η = Real.log (μ / h) / η - s := by
      rw [div_mul_eq_div_div, Real.log_div (div_pos hμ hh).ne' (Real.exp_pos _).ne', Real.log_exp,
        sub_div, mul_div_assoc, div_self hη.ne', mul_one]
    rw [hl, Int.ceil_sub_intCast]
    ring
  · rfl

theorem sum_integral_equals_weighted_sum {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) {h η : ℝ} (hh : 0 < h)
    (hη : 0 < η) : ∑ j ∈ Finset.range m, ∫ μ, (P.iterative_join h η j μ : ℝ) = h * P.wt η m k₀ k₁ := by
  have hj : ∀ j, ∫ μ, (P.iterative_join h η j μ : ℝ) = ∑ k ∈ Finset.Ico k₀ k₁,
      (P j k : ℝ) * (h * (Real.exp ((k + 1) * η) - Real.exp (k * η))) := by
    intro j
    rw [step_function_decomposition.step_function_as_sum_of_indicators hP hh hη j, integral_finset_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hle : h * Real.exp (k * η) ≤ h * Real.exp ((k + 1) * η) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hh.le
      rw [integral_indicator_const _ measurableSet_Ioc, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.2 hle), smul_eq_mul]
      ring
    · intro k _
      exact (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  simp only [hj, wt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

end grid_function_type

end spectral_character_approximation
