module
public import Proofs.integrated_counting_convexity
import Proofs.step_function_oscillation
import Proofs.monotone_translation_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

private theorem measure_compatible_with_meet (C : M.filtration_x) (S T : M.Sub Unit) (h : ∀ j, C.c j ≤ T ∨ T ≤ C.c j) :
    finite_strict_complete_distance.theta_log_map (C.chain_order_hom Unit S ⊓ C.chain_order_hom Unit T) = finite_strict_complete_distance.theta_log_map (S ⊓ T) := by
  refine Eq.trans ?_ (C.map_gen_x.length_preserved_by_graded Unit (S ⊓ T))
  show _ = finite_strict_complete_distance.theta_log_map (C.chain_order_hom Unit (S ⊓ T))
  rw [← inf_idem (C.chain_order_hom Unit (S ⊓ T)), C.comorphism_inter_preserved, C.comorphism_inter_preserved]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j.succ with l | l
  · rw [inf_idem, finite_strict_complete_distance.map_preserves_meet_matroid_filtration_valuation _ (by rwa [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id])]
  have z : ∀ U ≤ T, finite_strict_complete_distance.interval_submodule_map (C.triangle_inequality_gsm j) Unit U = ⊥ := fun U hU =>
    le_bot_iff.1 (((finite_strict_complete_distance.map_le_iff_matroid_filtration_valuation _).2 (inf_le_left.trans (le_sup_of_le_right
      (by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id]; exact hU.trans l)))).trans (finite_strict_complete_distance.interval_map_preserves_bot _ Unit).le)
  rw [z T le_rfl, z _ inf_le_right, inf_bot_eq, inf_bot_eq]
private theorem pairing_invariant_under_projection (C : M.filtration_x) (x y : M.F) (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    fin_sum_inclusion (C.chain_module_map x) (C.chain_module_map y) = fin_sum_inclusion x y := by
  rw [step_function_structure_entropy_decomposition_determinant.invariant_2, step_function_structure_entropy_decomposition_determinant.invariant_2, step_function_structure_entropy_decomposition_determinant.joint_measure_uniqueness (C.chain_module_map x) (C.chain_module_map y) (μ := x.joint_step_measure y) fun a b => by
    rw [step_function_structure_entropy_decomposition_determinant.joint_cdf_quadrant_formula]; exact (measure_compatible_with_meet C _ _ (h · b)).symm]

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.lift_sum_formula = 1) (boolean_component_weight : has_standard_column_property v)
include hm boolean_component_weight
theorem weight_subadditivity_with_shift (z : M.F) (y : κ → M.F) (β : κ → ℝ) :
    integrated_counting_function v (fun i => z ⊞₂ y i) β ≤ integrated_counting_function v y β + Fintype.card ρ * z.step_mean := by
  rw [eq_shifted_step_val hm boolean_component_weight, eq_shifted_step_val hm boolean_component_weight, ← step_oscillation_discrepancy.valuation_of_scalar_mul, add_comm, ← step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
  exact step_function_structure_entropy_decomposition_determinant.avg_monotone (step_oscillation_discrepancy.step_function_subadditivity boolean_component_weight z y β)
theorem weight_nonexpansive_under_distance_decreasing_map {M' : finite_strict_complete_distance.{u} K} (d : finite_strict_complete_distance.chain_transfer_class M M') (y : κ → M.F) (β : κ → ℝ) :
    integrated_counting_function v (fun i => d.to_module_map (y i)) β ≤ integrated_counting_function v y β := by
  refine integral_mono (integrable_of (d.lift_sum_formula.trans hm) boolean_component_weight _ β) (integrable_of hm boolean_component_weight y β) fun b => ?_
  simp only [counting_function_with_offset, finite_strict_complete_distance.chain_transfer_class.step_eval_eq]
  exact sub_le_sub_right (step_oscillation_discrepancy.map_le_step_oscillation_discrepancy d _) _
private theorem weight_nonincreasing_scalar_mult_null {z : M.F} (hz : z.step_mean = 0) (y : κ → M.F) (β : κ → ℝ) (ϱ : ℝ≥0) :
    integrated_counting_function v (fun i => ϱ • z ⊞₂ y i) β ≤ integrated_counting_function v y β := by
  simpa only [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hz, mul_zero, add_zero] using weight_subadditivity_with_shift hm boolean_component_weight (ϱ • z) y β
theorem weight_antitone_in_scalar_null {z : M.F} (hz : z.step_mean = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 => integrated_counting_function v (fun i => ϱ • z ⊞₂ y i) β := fun ϱ bound_3 h => by
  have e : ∀ i, bound_3 • z ⊞₂ y i = (bound_3 - ϱ) • z ⊞₂ (ϱ • z ⊞₂ y i) := fun i => by
    rw [op_commutativity _ (ϱ • z ⊞₂ y i), op_commutativity (ϱ • z), step_function_structure_entropy_decomposition_determinant.scalar_translation_compose, add_tsub_cancel_of_le h, op_commutativity]
  simpa only [← e] using weight_nonincreasing_scalar_mult_null hm boolean_component_weight hz (fun i => ϱ • z ⊞₂ y i) β (bound_3 - ϱ)
theorem weight_approximation_by_step_element {z : M.F} (hz : z.step_mean = 0) (le_add_dup : ∀ a, z.measure_m_equals_opaque_constant {a} = 0) (C : M.filtration_x)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      integrated_counting_function v (fun i => ϱ • z ⊞₂ y i) β ≤ integrated_counting_function v (fun i => C.chain_module_map (y i)) β + ε := by
  have hm' : C.to_onnf_abbrev.lift_sum_formula = 1 := C.map_gen_x.lift_sum_formula.trans hm
  suffices h : ∀ (w : κ → M.F), ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      integrated_counting_function v (fun i => ϱ • z ⊞₂ w i) 0 ≤ integrated_counting_function v (fun i => C.chain_module_map (w i)) 0 + ε by
    intro ε hε
    filter_upwards [h (fun i => (y i).translate_step (β i)) ε hε] with ϱ h_kernel_cond
    rw [scalar_shift hm boolean_component_weight, scalar_shift hm' boolean_component_weight]
    simp only [op_commutativity (ϱ • z), ← step_function_structure_entropy_decomposition_determinant.shift_convolution_commute] at h_kernel_cond ⊢
    exact h_kernel_cond
  intro w ε hε
  have : ∀ j, ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a := fun j => by
    simpa only [exists_or, exists_const] using hC j
  choose g hg using this
  have hd : Tendsto (fun A : ℝ≥0 => ∑ i, dist ((w i).is_rat_trunc A) (w i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => (step_function_structure_entropy_decomposition_determinant.scale_tendsto_identity (w i)).dist (tendsto_const_nhds (x := w i))
  obtain ⟨A, hA⟩ := ((tendsto_order.1 hd).2 (ε / 3) (by positivity)).exists
  filter_upwards [eventually_ne_atTop 0,
    (tendsto_order.1 (step_oscillation_discrepancy.tendsto_sum_fintype_card_weighted_to_zero C (g := g) (ξ := A) (κ := κ) le_add_dup)).2 (ε / 3) (by positivity)]
    with ϱ h_kernel_cond hl
  have cmp : ∀ j a, C.c j ≤ (ϱ • z).step a ∨ (ϱ • z).step a ≤ C.c j := fun j a => by
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_kernel_cond]
    rcases hg j with h | h | h <;> rw [h]
    exacts [.inr le_top, .inl bot_le, (le_total (g j) (a / ϱ)).symm.imp (z.anti ·) (z.anti ·)]
  have e : ∀ u, C.chain_module_map (ϱ • z ⊞₂ u) = ϱ • C.chain_module_map z ⊞₂ C.chain_module_map u := fun u => by
    rw [← C.cone_map_eq_cofinite_map, C.map_gen_x.equivariant_map_additive (by rw [hermitian_trace_form_symmetric, C.cone_map_eq_cofinite_map, C.cone_map_eq_cofinite_map, pairing_invariant_under_projection C u _ cmp, hermitian_trace_form_symmetric]),
      C.map_gen_x.equivariant_map_smul]; rfl
  have g_inverse_lipschitz := weight_nonincreasing_scalar_mult_null hm' boolean_component_weight (z := C.chain_module_map z) ((C.map_gen_x.determinant_preserves_second_component z).trans hz)
    (fun i => C.chain_module_map ((w i).is_rat_trunc A)) 0 ϱ
  simp only [← e] at g_inverse_lipschitz
  have e1 := (lipschitz_bound_entropy_decomposition_determinant hm boolean_component_weight (fun i => ϱ • z ⊞₂ w i) (fun i => ϱ • z ⊞₂ (w i).is_rat_trunc A) 0).trans
    (Finset.sum_le_sum fun i _ => (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (by rw [dist_self, zero_add, dist_comm]))
  have e2 := (lipschitz_bound_entropy_decomposition_determinant hm' boolean_component_weight (fun i => C.chain_module_map ((w i).is_rat_trunc A)) (fun i => C.chain_module_map (w i)) 0).trans
    (Finset.sum_le_sum fun i _ => (C.map_gen_x.determinant_lipschitz_one.dist_le_mul _ _).trans (by rw [NNReal.coe_one, one_mul]))
  linarith [abs_le.1 e1, abs_le.1 e2, g_inverse_lipschitz,
    step_oscillation_discrepancy.aggregation_discrepancy_bound C hg (fun i => step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps (w i) A) h_kernel_cond hm boolean_component_weight A.coe_nonneg]
end

end entropy_decomposition_determinant
