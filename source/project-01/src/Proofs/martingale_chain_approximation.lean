module

public import Proofs.approximation_condition

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space valued_lattice
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace step_approximation_integrability

omit [Infinite K] in
theorem integrability_step_minus_step_function (c : step_function_structure_matrix_step_filtration_foundations M) (χ : integral_element_structure M → ℝ) (h₀ : χ (integral_element_structure.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (integral_element_structure.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrable_step_minus_indicator_entropy_decomposition_determinant c.anti c.fin (fun a ha => (basis_leq_const_top _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha).antisymm (const_bot_leq_basis _)) χ h₀

omit [Infinite K] in
theorem integrable_step_step_approximation_integrability (c : step_function_structure_matrix_step_filtration_foundations M) : Integrable fun a => (c.step a).bound_sum_involving_T6 := by
  simpa [(integral_element_structure.const_bounded_density_zero _).2] using integrability_step_minus_step_function c integral_element_structure.bound_sum_involving_T6 (integral_element_structure.const_bounded_density_zero _).2

def compose_chain_with_monotone_map (y : martingale_type_via_monotone_linear_growth Λ M) (fin : (range y.step).Finite) (F : iteration_data Λ M → integral_element_structure M) (mono : MonotoneOn F (range y.step))
    (deg : ∀ a, (F (y.step a)).bdd_above_condition) (top : F ⊤ = integral_element_structure.const ⊤) (bot : F ⊥ = integral_element_structure.const ⊥) : step_function_structure_matrix_step_filtration_foundations M where
  step a := F (y.step a)
  fin := range_comp F y.step ▸ fin.image F
  deg := deg
  anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
  left a := by
    obtain ⟨b, hb, e⟩ := step_function_structure_entropy_decomposition_determinant.finite_range_implies_eventually_constant fin a
    refine ⟨a - b, sub_pos.2 hb, fun s hs => congrArg F (le_antisymm (e ▸ y.anti ?_) (y.anti hs.2))⟩
    simpa using hs.1.le
  low := by
    obtain ⟨R, hR⟩ := step_function_structure_entropy_decomposition_determinant.exists_bounded_radius fin
    exact ⟨-R, by rw [hR.low _ le_rfl, top]⟩
  high := by
    obtain ⟨R, hR⟩ := step_function_structure_entropy_decomposition_determinant.exists_bounded_radius fin
    exact ⟨R + 1, by rw [hR.high _ (lt_add_one _), bot]⟩

theorem gen_of_const_eq {f : ℕ} {𝔟 : integral_element_structure M} {S : M.Sub Unit} (e : 𝔟 = integral_element_structure.const S) (h : 𝔟.bdd_above_condition) :
    iteration_data.gen Λ f 𝔟 h = iteration_data.const_nat_is_pred Λ S := by
  subst e; exact Subtype.ext (gen_const_sub_evaluates_to_sub f S h)

theorem approximate_chain_by_cofinal {y : martingale_type_via_monotone_linear_growth Λ M} (fin : (range y.step).Finite) (hy : ∀ a, (y.step a).bound_sum_involving_T6 ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ c : step_function_structure_matrix_step_filtration_foundations M, dist y (c.martingale_from_chain Λ f) ≤ ε ∧ c.bound_sum_involving_T6 / Λ.Q f ≤ y.bound_sum_involving_T6 + ε := by
  obtain ⟨R, hR⟩ := step_function_structure_entropy_decomposition_determinant.exists_bounded_radius fin
  obtain ⟨δ, hδ, δ₁, δ₂⟩ : ∃ δ > 0, 16 * (R : ℝ) ^ 2 * δ ≤ ε ^ 2 ∧ 2 * R * δ ≤ ε := by
    have small : ∀ (C : ℝ) {e : ℝ}, 0 < e → ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * δ ≤ e := fun C e he =>
      nhdsWithin_le_nhds ((continuous_const_mul C).continuousAt.eventually_le_const (by simpa using he))
    exact (eventually_mem_nhdsWithin.and ((small _ (sq_pos_of_pos hε)).and (small _ hε))).exists
  have mem : ∀ a, y.step a ∈ fin.toFinset := fun a => fin.mem_toFinset.2 (mem_range_self a)
  filter_upwards [simultaneous_approximation_chain_with_bounds fin.toFinset (by rw [fin.coe_toFinset]; exact y.anti.isChain_range)
    (fun x hx => by obtain ⟨a, rfl⟩ := fin.mem_toFinset.1 hx; exact hy a) hδ] with f ⟨F, mono, good, top, bot⟩
  let c := compose_chain_with_monotone_map y fin F (fin.coe_toFinset ▸ mono) (fun a => (good _ (mem a)).fin) top bot
  have hc : step_function_structure_entropy_decomposition_determinant.bounded_support_step (c.martingale_from_chain Λ f) R :=
    ⟨fun a ha => (gen_of_const_eq ((congrArg F (hR.low a ha)).trans top) (c.deg a)).trans iteration_data.unit_submodule_map_top,
      fun a ha => (gen_of_const_eq ((congrArg F (hR.high a ha)).trans bot) (c.deg a)).trans iteration_data.unit_submodule_map_bot⟩
  have of_target : ∀ a, discr_abs_ge_one (y.step a) ((c.martingale_from_chain Λ f).step a) ≤ δ := fun a => (good _ (mem a)).of_target
  refine ⟨c, (step_function_structure_entropy_decomposition_determinant.lp_dist_bound_off_set R.coe_nonneg hR hc (fun a => (rel_le_graded_stable_part _ _).trans (of_target a))
    fun a => (rel_le_graded_stable_part _ _).trans ((dist_comm_modular_lattice_metric_2 _ _).trans_le (of_target a))).trans (Real.sqrt_le_iff.2 ⟨hε.le, δ₁⟩), ?_⟩
  have defect_at_b : ∫ a, ((c.step a).bound_sum_involving_T6 / Λ.Q f - (y.step a).bound_sum_involving_T6.toReal) ≤ 2 * R * δ :=
    hR.integral_bound_by_range R.coe_nonneg fin (fun x => (F x).bound_sum_involving_T6 / Λ.Q f - x.bound_sum_involving_T6.toReal)
      (by simp [bot, (integral_element_structure.const_bounded_density_zero _).2, degree_component_bot_eq_zero]) (by simp [top, (integral_element_structure.const_bounded_density_zero _).2, degree_component_top_eq_zero])
      fun a => sub_le_iff_le_add'.2 (good _ (mem a)).dg
  rw [integral_sub ((integrable_step_step_approximation_integrability c).div_const _)
    (step_function_structure_entropy_decomposition_determinant.step_function_integrable_orthogonal_pair_lattice_steps_2 fin (fun S => S.bound_sum_involving_T6.toReal) (by simp [degree_component_bot_eq_zero]) (by simp [degree_component_top_eq_zero])), integral_div] at defect_at_b
  rw [martingale_type_via_monotone_linear_growth.bound_sum_involving_T6, eq_integral_of_finite_steps fin hy, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  exact (sub_le_iff_le_add'.1 defect_at_b).trans (add_le_add_right δ₂ _)

theorem approximate_element_by_cofinal (ξ : martingale_type_via_monotone_linear_growth Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : step_function_structure_matrix_step_filtration_foundations M, dist ξ (c.martingale_from_chain Λ f) ≤ ε := by
  obtain ⟨y, fin, hy, of_target⟩ := approx_by_finite_steps ξ (half_pos hε)
  filter_upwards [approximate_chain_by_cofinal fin hy (half_pos hε)] with f ⟨c, hc, _⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.martingale_from_chain Λ f)]⟩

theorem approximate_with_degree_bound {ξ : martingale_type_via_monotone_linear_growth Λ M} (h : ξ.martingale_integrable) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : step_function_structure_matrix_step_filtration_foundations M, dist ξ (c.martingale_from_chain Λ f) ≤ ε ∧ c.bound_sum_involving_T6 / Λ.Q f ≤ ξ.bound_sum_involving_T6 + ε := by
  obtain ⟨y, fin, hy, of_target, le⟩ := approx_by_finite_steps_with_bound h (half_pos hε)
  filter_upwards [approximate_chain_by_cofinal fin hy (half_pos hε)] with f ⟨c, hc, dg⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.martingale_from_chain Λ f)], by linarith⟩

end step_approximation_integrability
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
