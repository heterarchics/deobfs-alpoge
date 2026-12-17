import Proofs.viscosity_solution_equiv
import Proofs.circle_sup_continuous_majorant
import Proofs.circle_avg_polynomial_approx
import Proofs.subharmonic_mean_value
import Proofs.hessian_smoothness_lemmas

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open bounded_height_framework_2.main_multivariable_approximation.sup_inf_transform_circle bounded_height_framework_2.main_multivariable_approximation.circle_average_polynomial_approximation
  bounded_height_framework_2.main_multivariable_approximation.subharmonic_mean_value_property bounded_height_framework_2.main_multivariable_approximation.hessian_and_smoothness

namespace bounded_height_framework_2.main_multivariable_approximation

theorem hypothesis_implies_conclusion_a : second_deriv_axioms_imply_solution_concept_equivalence := by
  intro hL n Ω w sym_implies hw
  refine ⟨fun ht => ⟨hw, fun y v hD => ?_⟩, subharmonic_implies_mean_value sym_implies⟩
  rcases eq_or_ne v 0 with rfl | ratio_le_sum_cross
  · simp [Real.circleAverage_const]
  have hS : ∀ ζ ∈ sphere (0 : ℂ) 1, y + ζ • v ∈ Ω := fun ζ hζ =>
    hD ζ (sphere_subset_closedBall hζ)
  have hcont : Continuous fun ζ : ℂ => y + ζ • v := by fun_prop
  have h_upper_semicontinuous : UpperSemicontinuousOn (fun ζ : ℂ => w (y + ζ • v)) (sphere 0 1) :=
    hw.1.comp (g := fun ζ : ℂ => y + ζ • v) hcont.continuousOn hS
  have hb : ∃ b, ∀ ζ ∈ sphere (0 : ℂ) 1, b ≤ w (y + ζ • v) := by
    have key : ∀ ζ ∈ sphere (0 : ℂ) 1, ∃ b, ∀ᶠ ζ' in 𝓝 ζ, b ≤ w (y + ζ' • v) := by
      intro ζ hζ
      obtain ⟨b, hb⟩ := hw.2 _ (hS ζ hζ)
      exact ⟨b, hcont.continuousAt.eventually hb⟩
    choose! B hB using key
    obtain ⟨t, htS, hcov⟩ := (isCompact_sphere (0 : ℂ) 1).elim_nhds_subcover
      (fun ζ => {ζ' | B ζ ≤ w (y + ζ' • v)}) (fun ζ hζ => hB ζ hζ)
    refine ⟨-∑ ζ ∈ t, |B ζ|, fun ζ hζ => ?_⟩
    obtain ⟨h_q_4, h_mem_iunion, h_36⟩ := mem_iUnion₂.1 (hcov hζ)
    have hsum : |B h_q_4| ≤ ∑ ζ ∈ t, |B ζ| :=
      Finset.single_le_sum (f := fun ζ => |B ζ|) (fun _ _ => abs_nonneg _) h_mem_iunion
    have hle : B h_q_4 ≤ w (y + ζ • v) := h_36
    linarith [neg_abs_le (B h_q_4)]
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨h, hh, hgh, h_majorant_bound⟩ := continuous_majorant_circle_average h_upper_semicontinuous hb (δ := δ / 4) (by positivity)
  obtain ⟨P, hP⟩ := approximate_real_part_by_polynomial (h := fun ζ => h ζ + δ / 4) (hh.add continuous_const)
    (δ := δ / 4) (by positivity)
  have hle : w y ≤ (P.eval 0).re := maximum_principle_polynomial_bound hL sym_implies hw ht ratio_le_sum_cross hD P fun ζ hζ => by
    have h1 := hP ζ hζ
    have h2 := hgh ζ hζ
    rw [abs_lt] at h1
    linarith [h1.1]
  have hPc : Continuous fun ζ => (P.eval ζ).re := Complex.continuous_re.comp P.continuous
  have hmono : Real.circleAverage (fun ζ => (P.eval ζ).re) 0 1 ≤
      Real.circleAverage (fun ζ => h ζ + δ / 2) 0 1 := by
    apply Real.circleAverage_mono hPc.continuousOn.circleIntegrable'
      (hh.add continuous_const).continuousOn.circleIntegrable'
    intro ζ hζ
    have h1 := hP ζ (by simpa using hζ)
    rw [abs_lt] at h1
    show (P.eval ζ).re ≤ h ζ + δ / 2
    linarith [h1.2]
  rw [circle_average_at_zero_equals_value] at hmono
  have height_sum_bound_root_of_unity_height : Real.circleAverage (fun ζ => h ζ + δ / 2) 0 1 = Real.circleAverage h 0 1 + δ / 2 := by
    rw [Real.circleAverage_fun_add hh.continuousOn.circleIntegrable'
      continuous_const.continuousOn.circleIntegrable', Real.circleAverage_const]
  linarith

end bounded_height_framework_2.main_multivariable_approximation
