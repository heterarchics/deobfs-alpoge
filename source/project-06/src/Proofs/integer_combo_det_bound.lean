import Proofs.minkowski_reduced_basis

namespace bounded_height_framework.algebraic_number_theory_minkowski
open MeasureTheory
open Submodule

theorem exists_nonzero_integer_combo_bounded_by_det (d : ℕ) (hd : 0 < d) (v : Fin d → Fin d → ℝ) (boolean_component_weight : LinearIndependent ℝ v) :
    ∃ x ∈ span ℤ (Set.range v), x ≠ 0 ∧ ∀ i, |x i| ^ d ≤ |(Matrix.of v).det| := by
  classical
  have : NeZero d := ⟨hd.ne'⟩
  set b : Module.Basis (Fin d) ℝ (Fin d → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank boolean_component_weight (by simp)
  have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank boolean_component_weight _
  set D : ℝ := |(Matrix.of v).det| with hD
  set c : ℝ := D ^ (1 / (d : ℝ)) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg (abs_nonneg _) _
  have hcd : c ^ d = D := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]
  have : Countable (span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (span ℤ (Set.range b)))
  have fundamental_domain_covering_bound_result := ZSpan.isAddFundamentalDomain' b (volume : MeasureTheory.Measure (Fin d → ℝ))
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin d → ℝ) ≤
      volume (Metric.closedBall (0 : Fin d → ℝ) c) := by
    rw [ZSpan.volume_fundamentalDomain, Real.volume_pi_closedBall _ hc0, Module.finrank_fin_fun,
      Fintype.card_fin, hb, ← hD, mul_pow, hcd, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, mul_comm]
  obtain ⟨x, hx0, hxs⟩ := MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    fundamental_domain_covering_bound_result (fun y hy => by simpa using hy) (convex_closedBall _ _) (isCompact_closedBall _ _) hvol
  refine ⟨x, ?_, ?_, fun i => ?_⟩
  · rw [← hb]
    exact x.2
  · exact fun h => hx0 (Subtype.ext h)
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hc0] at hxs
    rw [← hcd]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hxs i) d

end bounded_height_framework.algebraic_number_theory_minkowski
