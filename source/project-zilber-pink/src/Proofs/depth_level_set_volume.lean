module
public import Proofs.integral_log_upper_bound

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.CoefficientData

open MeasureTheory Set
open scoped ENNReal

def depth (m c μ : ℝ) : ℝ := (volume {v : ℝ | 0 < v ∧ ENNReal.ofReal c < antitone_on_interval m v μ}).toReal

def depth_level_set (m c μ : ℝ) : Set ℝ := {v : ℝ | 0 < v ∧ ENNReal.ofReal c < antitone_on_interval m v μ}

theorem nonpositive_mu_gives_zero (m v : ℝ) {μ : ℝ} (hμ : μ ≤ 0) : antitone_on_interval m v μ = 0 := by
  have h : μ / 2 ≤ 0 := by linarith
  simp [antitone_on_interval, Set.Ioo_eq_empty_of_le h]

theorem depth_level_set_empty_nonpositive_mu {m μ : ℝ} (c : ℝ) (hμ : μ ≤ 0) : depth_level_set m c μ = ∅ := by
  ext v
  simp [depth_level_set, nonpositive_mu_gives_zero m v hμ]

theorem depth_level_set_subset_interval {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    depth_level_set m c μ ⊆ Ioo 0 (m * min μ 1 / 8) := by
  rintro v ⟨cons_le_sum_pairs, hlt⟩
  refine ⟨cons_le_sum_pairs, ?_⟩
  by_contra independent_on_Z
  push_neg at independent_on_Z
  have z_sub_x_ne_zero : m * min μ 1 ≤ 8 * v := by linarith
  rw [integral_vanishes_large_v hm hμ z_sub_x_ne_zero] at hlt
  simp at hlt

theorem volume_bound {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) :
    volume (depth_level_set m c μ) ≤ ENNReal.ofReal (m * min μ 1 / 8) := by
  calc volume (depth_level_set m c μ) ≤ volume (Ioo 0 (m * min μ 1 / 8)) :=
        measure_mono (depth_level_set_subset_interval hm hμ)
    _ = ENNReal.ofReal (m * min μ 1 / 8) := by rw [Real.volume_Ioo, sub_zero]

theorem volume_ne_top {m : ℝ} (hm : 0 < m) (c μ : ℝ) : volume (depth_level_set m c μ) ≠ ⊤ := by
  rcases le_or_gt μ 0 with h | h
  · simp [depth_level_set_empty_nonpositive_mu c h]
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_bound hm h)

theorem depth_bound_x {m c μ : ℝ} (hm : 0 < m) (hμ : 0 < μ) : depth m c μ ≤ m * min μ 1 / 8 := by
  have hM : 0 ≤ m * min μ 1 / 8 :=
    div_nonneg (mul_nonneg hm.le (le_min hμ.le zero_le_one)) (by norm_num)
  calc depth m c μ = (volume (depth_level_set m c μ)).toReal := rfl
    _ ≤ (ENNReal.ofReal (m * min μ 1 / 8)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (volume_bound hm hμ)
    _ = m * min μ 1 / 8 := ENNReal.toReal_ofReal hM

theorem depth_monotone_in_c {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c) : Monotone (depth m c) := by
  intro μ μ' h
  show (volume (depth_level_set m c μ)).toReal ≤ (volume (depth_level_set m c μ')).toReal
  rcases le_or_gt μ 0 with h0 | h0
  · rw [depth_level_set_empty_nonpositive_mu c h0]
    simp
  · refine ENNReal.toReal_mono (volume_ne_top hm c μ') (measure_mono ?_)
    rintro v ⟨boolean_component_weight, hlt⟩
    exact ⟨boolean_component_weight, lt_of_lt_of_le hlt (integral_monotone_in_mu m v h)⟩

theorem depth_antitone_in_mu {m : ℝ} (hm : 0 < m) (μ : ℝ) : Antitone fun c : ℝ => depth m c μ := by
  intro c c' h
  show (volume (depth_level_set m c' μ)).toReal ≤ (volume (depth_level_set m c μ)).toReal
  refine ENNReal.toReal_mono (volume_ne_top hm c μ) (measure_mono ?_)
  rintro v ⟨boolean_component_weight, hlt⟩
  exact ⟨boolean_component_weight, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hlt⟩

theorem depth_lt_implies_ofReal_lt {m c μ v : ℝ} (hm : 0 < m) (boolean_component_weight : 0 < v) (h : v < depth m c μ) :
    ENNReal.ofReal c < antitone_on_interval m v μ := by
  by_contra hle
  push_neg at hle
  have hsub : depth_level_set m c μ ⊆ Ioo 0 v := by
    rintro w ⟨hw, hlt⟩
    refine ⟨hw, ?_⟩
    by_contra hwv
    push_neg at hwv
    exact lt_irrefl _ (lt_of_lt_of_le hlt ((integral_antitone_in_v hm hwv μ).trans hle))
  have hle' : depth m c μ ≤ v := by
    calc depth m c μ = (volume (depth_level_set m c μ)).toReal := rfl
      _ ≤ (volume (Ioo (0 : ℝ) v)).toReal := ENNReal.toReal_mono (by simp) (measure_mono hsub)
      _ = v := by rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal boolean_component_weight.le]
  linarith

theorem ofReal_lt_implies_depth_ge {m c μ v : ℝ} (hm : 0 < m) (boolean_component_weight : 0 < v)
    (h : ENNReal.ofReal c < antitone_on_interval m v μ) : v ≤ depth m c μ := by
  have hsub : Ioc 0 v ⊆ depth_level_set m c μ := by
    rintro w ⟨hw, hwv⟩
    exact ⟨hw, lt_of_lt_of_le h (integral_antitone_in_v hm hwv μ)⟩
  calc v = (volume (Ioc (0 : ℝ) v)).toReal := by
        rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal boolean_component_weight.le]
    _ ≤ (volume (depth_level_set m c μ)).toReal :=
        ENNReal.toReal_mono (volume_ne_top hm c μ) (measure_mono hsub)
    _ = depth m c μ := rfl

end additive_combinatorics_sieve.CoefficientData
