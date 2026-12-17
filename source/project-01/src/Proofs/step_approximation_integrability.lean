module

public import Proofs.martingale_integral
public import Proofs.step_integral_convergence

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space valued_lattice
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace step_approximation_integrability

def neg_step_approximation_integrability (x : iteration_data Λ M) : EReal := -(x.bound_sum_involving_T6 : EReal)

theorem degree_component_top_eq_zero : iteration_data.bound_sum_involving_T6 (⊤ : iteration_data Λ M) = 0 := iteration_data.unit_submodule_map_top (Λ := Λ) (M := M) ▸ iteration_data.norm_of_trivial_submodule ⊤
theorem degree_component_bot_eq_zero : iteration_data.bound_sum_involving_T6 (⊥ : iteration_data Λ M) = 0 := iteration_data.unit_submodule_map_bot (Λ := Λ) (M := M) ▸ iteration_data.norm_of_trivial_submodule ⊥

omit [Infinite K] in
private theorem neg_le_iff_x {x : iteration_data Λ M} {c : EReal} : c ≤ neg_step_approximation_integrability x ↔ c ≤ 0 ∧ x.bound_sum_involving_T6 ≤ (-c).toENNReal := by
  rw [neg_step_approximation_integrability, EReal.le_neg]
  refine ⟨fun h => ⟨EReal.neg_le_neg_iff.1 ?_, ?_⟩, fun h => ?_⟩
  · simpa using (EReal.coe_ennreal_nonneg _).trans h
  · simpa using EReal.toENNReal_le_toENNReal h
  · rw [← EReal.coe_toENNReal (x := -c) (by simpa using EReal.neg_le_neg_iff.2 h.1)]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 h.2

theorem neg_is_lsc_bot : step_function_structure_entropy_decomposition_determinant.degree_structure (neg_step_approximation_integrability : iteration_data Λ M → EReal) where
  bot := by simp [neg_step_approximation_integrability, degree_component_bot_eq_zero]
  top := by simp [neg_step_approximation_integrability, degree_component_top_eq_zero]
  ne_top x := by simp [neg_step_approximation_integrability]
  sup x y := by
    have neg : ∀ a b : ℝ≥0∞, -(a : EReal) + -(b : EReal) = -((a + b : ℝ≥0∞) : EReal) := fun a b => by
      rw [EReal.coe_ennreal_add, EReal.neg_add (by simp) (by simp), sub_eq_add_neg]
    rw [neg_step_approximation_integrability, neg_step_approximation_integrability, neg_step_approximation_integrability, neg_step_approximation_integrability, neg, neg, EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact iteration_data.norm_submodular_inequality_complete_lattice_valuation_rank_2 x y
  projection_image_open_perturbation := by
    let := valued_lattice.metric_space_instance_modular_lattice_metric_2 (L := iteration_data Λ M)
    refine upperSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
    exact neg_le_iff_x.2 ⟨(neg_le_iff_x.1 (hx 0)).1, iteration_data.limit_bound x y _ (tendsto_iff_dist_tendsto_zero.1 lim)
      fun i => (neg_le_iff_x.1 (hx i)).2⟩

theorem neg_at_zero : step_function_structure_entropy_decomposition_determinant.quadratic_form_optimality_structure (neg_step_approximation_integrability : iteration_data Λ M → EReal) 0 := by
  refine ⟨fun S => by simp [neg_step_approximation_integrability, EReal.coe_ennreal_nonneg], fun a => ?_⟩
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
  split_ifs <;> simp [neg_step_approximation_integrability, degree_component_top_eq_zero, degree_component_bot_eq_zero]

theorem integrable_step_integral_formula (ξ : martingale_type_via_monotone_linear_growth Λ M) : step_function_structure_entropy_decomposition_determinant.codimension_irreducible_component_dimension_3 neg_step_approximation_integrability 0 ξ = ξ.matrix_entries_are_polynomials_of_bounded_degree := by
  simp [step_function_structure_entropy_decomposition_determinant.codimension_irreducible_component_dimension_3, martingale_type_via_monotone_linear_growth.matrix_entries_are_polynomials_of_bounded_degree, neg_step_approximation_integrability, sub_eq_add_neg]

theorem lower_semicontinuous : LowerSemicontinuous (martingale_type_via_monotone_linear_growth.matrix_entries_are_polynomials_of_bounded_degree : martingale_type_via_monotone_linear_growth Λ M → ℝ≥0∞) :=
  funext (integrable_step_integral_formula (Λ := Λ) (M := M)) ▸ neg_at_zero.degree_integral_lower_semicontinuous neg_is_lsc_bot

theorem step_ne_infinity {ξ : martingale_type_via_monotone_linear_growth Λ M} (fin : (range ξ.step).Finite) (h : ξ.martingale_integrable) (a : ℝ) : (ξ.step a).bound_sum_involving_T6 ≠ ∞ := by
  obtain ⟨b, hb, e⟩ := step_function_structure_entropy_decomposition_determinant.finite_range_implies_eventually_constant fin a
  refine fun top => h (top_le_iff.1 (le_trans ?_ (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∞) fun c hc => by
    rw [← top, le_antisymm (ξ.anti hc.1 |>.trans e.le) (ξ.anti hc.2)]]
  simp [hb]

theorem eq_integral_of_finite_steps {ξ : martingale_type_via_monotone_linear_growth Λ M} (fin : (range ξ.step).Finite) (h : ∀ a, (ξ.step a).bound_sum_involving_T6 ≠ ∞) :
    ξ.matrix_entries_are_polynomials_of_bounded_degree = ENNReal.ofReal (∫ a, (ξ.step a).bound_sum_involving_T6.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (step_function_structure_entropy_decomposition_determinant.step_function_integrable_orthogonal_pair_lattice_steps_2 fin (fun S => S.bound_sum_involving_T6.toReal) (by simp [degree_component_bot_eq_zero]) (by simp [degree_component_top_eq_zero]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h _), martingale_type_via_monotone_linear_growth.matrix_entries_are_polynomials_of_bounded_degree]

theorem approx_by_finite_steps_with_bound {ξ : martingale_type_via_monotone_linear_growth Λ M} (h : ξ.martingale_integrable) {ε : ℝ} (hε : 0 < ε) : ∃ y : martingale_type_via_monotone_linear_growth Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).bound_sum_involving_T6 ≠ ∞) ∧ dist ξ y < ε ∧ y.bound_sum_involving_T6 ≤ ξ.bound_sum_involving_T6 := by
  obtain ⟨y, fin, -, of_target, le⟩ := neg_at_zero.degree_integral_approximation neg_is_lsc_bot ξ hε
  rw [integrable_step_integral_formula, integrable_step_integral_formula] at le
  exact ⟨y, fin, step_ne_infinity fin (ne_top_of_le_ne_top h le), of_target, ENNReal.toReal_mono h le⟩

theorem approx_by_finite_steps (ξ : martingale_type_via_monotone_linear_growth Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ y : martingale_type_via_monotone_linear_growth Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).bound_sum_involving_T6 ≠ ∞) ∧ dist ξ y < ε := by
  have dense := step_function_structure_entropy_decomposition_determinant.finite_range_in_dense_set_is_dense (𝒟 := {x : iteration_data Λ M | x.bound_sum_involving_T6 ≠ ∞}) (by simp [degree_component_top_eq_zero]) (by simp [degree_component_bot_eq_zero])
    (fun x hx y hy => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (le_self_add.trans (iteration_data.norm_submodular_inequality_complete_lattice_valuation_rank_2 x y)))
    fun x δ hδ => by
      obtain ⟨f, 𝔟, h, of_target⟩ := x.2 _ (half_pos hδ)
      exact ⟨iteration_data.gen Λ f 𝔟 h, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iteration_data.norm_of_generated_bounded f 𝔟 h),
        ((iteration_data.dist_le_iff_pointwise x (iteration_data.gen Λ f 𝔟 h) _).2 of_target).trans_lt (half_lt_self hδ)⟩
  obtain ⟨y, hy, of_target⟩ := Metric.mem_closure_iff.1 (dense ξ) ε hε
  exact ⟨y, hy.1, hy.2, of_target⟩

end step_approximation_integrability
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
