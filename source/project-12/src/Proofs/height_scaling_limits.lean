module

public import Proofs.weighted_sum_integral_bounds
import Proofs.step_oscillation_discrepancy
import Proofs.lipschitz_step_function_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.top_val = 1) (boolean_component_weight : has_standard_column_property v)
include hm boolean_component_weight
theorem height_sub_additive_bound (z : M.F) (y : κ → M.F) (β : κ → ℝ) :
    integrated_counting_function v (fun i => z ⊞₂ y i) β ≤ integrated_counting_function v y β + Fintype.card ρ * z.step_mean := by
  rw [support_eq_step_subobject hm boolean_component_weight, support_eq_step_subobject hm boolean_component_weight, ← step_oscillation_discrepancy.eq_card_mul, add_comm, ← step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
  exact step_function_structure_entropy_decomposition_determinant.value_monotone_in_step (step_oscillation_discrepancy.step_le_step boolean_component_weight z y β)
theorem height_monotone_under_map_entropy_decomposition_determinant {M' : finite_strict_complete_distance.{u} K} (d : finite_strict_complete_distance.submodule_morphism M M') (y : κ → M.F) (β : κ → ℝ) :
    integrated_counting_function v (fun i => d.to_module_map (y i)) β ≤ integrated_counting_function v y β :=
  integral_mono (integrable_weighted_sum (d.top_val.trans hm) boolean_component_weight _ β) (integrable_weighted_sum hm boolean_component_weight y β)
    fun _ => sub_le_sub_right (step_oscillation_discrepancy.map_le_step_oscillation_discrepancy d _) _
theorem height_antitone_in_scaling {z : M.F} (hz : z.step_mean = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 => integrated_counting_function v (fun i => ϱ • z ⊞₂ y i) β := by
  intro ϱ bound_3 h
  obtain ⟨η, rfl⟩ := exists_add_of_le h
  have split : ∀ i, (ϱ + η) • z ⊞₂ y i = η • z ⊞₂ (ϱ • z ⊞₂ y i) := fun i => by
    rw [add2_comm, ← step_function_structure_entropy_decomposition_determinant.parallel_translation_additivity, add2_comm, add2_comm (y i)]
  simp only [split]
  simpa [step_function_structure_entropy_decomposition_determinant.mass_smul, hz] using height_sub_additive_bound hm boolean_component_weight (η • z) (fun i => ϱ • z ⊞₂ y i) β
private theorem height_decreases_under_projection {z : M.F} (hz : z.step_mean = 0) (C : M.filtration_x)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) (ϱ : ℝ≥0) :
    integrated_counting_function v (fun i => C.step_chart_map (ϱ • z ⊞₂ y i)) β ≤ integrated_counting_function v (fun i => C.step_chart_map (y i)) β := by
  have eval_with_bound : ∀ x, inner_product_form (C.map_gen_x.to_module_map z) (C.map_gen_x.to_module_map x) = inner_product_form z x := fun x => C.quotient_dist_eq_when_additive hC (by
    rw [inner_product_form, dist_self_add_eq_norm, norm_add_sq_x, dist_self_eq_norm_sq]
    ring)
  have box : ∀ i, C.step_chart_map (ϱ • z ⊞₂ y i) = C.map_gen_x.to_module_map (ϱ • z) ⊞₂ C.step_chart_map (y i) := fun i =>
    C.map_gen_x.smul_preserves_sup (by rw [C.map_gen_x.group_action_smul_linear, bregman_smul_left, bregman_smul_left, eval_with_bound])
  simp only [box]
  simpa [C.map_gen_x.field_preserved_under_projection_spectral_projection_determinant_3, step_function_structure_entropy_decomposition_determinant.mass_smul, hz] using
    height_sub_additive_bound (C.map_gen_x.top_val.trans hm) boolean_component_weight (C.map_gen_x.to_module_map (ϱ • z)) (fun i => C.step_chart_map (y i)) β
private theorem height_limit_bound_beta_zero {z : M.F} (hz : z.step_mean = 0) (weight_level_equals_N : ∀ a, z.C_measure_equals {a} = 0) (C : M.filtration_x)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) {y : κ → M.F} {ξ : ℝ≥0} (hy : ∀ i, (y i).bounded_support_step ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ϱ : ℝ≥0 in atTop, integrated_counting_function v (fun i => ϱ • z ⊞₂ y i) 0 ≤ integrated_counting_function v (fun i => C.step_chart_map (y i)) 0 + ε := by
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a by
    simpa only [exists_or, exists_const] using hC j
  filter_upwards [(step_oscillation_discrepancy.oscillation_sum_tendsto_zero (κ := κ) (g := g) (ξ := ξ) C weight_level_equals_N).eventually_lt_const hε, eventually_ne_atTop 0]
    with ϱ small h_kernel_cond
  linarith [step_oscillation_discrepancy.discrepancy_sum_bound C hg hy h_kernel_cond hm boolean_component_weight ξ.2, height_decreases_under_projection hm boolean_component_weight hz C hC y 0 ϱ]
theorem height_limit_bound_general {z : M.F} (hz : z.step_mean = 0) (weight_level_equals_N : ∀ a, z.C_measure_equals {a} = 0) (C : M.filtration_x)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      integrated_counting_function v (fun i => ϱ • z ⊞₂ y i) β ≤ integrated_counting_function v (fun i => C.step_chart_map (y i)) β + ε := by
  intro ε hε
  let x : κ → M.F := fun i => (y i).bounded_shift (β i)
  have clip : Tendsto (fun n : ℕ => ∑ i, dist (x i) ((x i).truncate_step n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => step_function_structure_entropy_decomposition_determinant.truncation_converges_orthogonal_pair_lattice_steps (x i)
  obtain ⟨n, hn⟩ := (clip.eventually_lt_const (show 0 < ε / 3 by positivity)).exists
  have hm' : C.full_step_window_sub.top_val = 1 := C.map_gen_x.top_val.trans hm
  have h_counting_diff : integrated_counting_function v (fun i => C.step_chart_map ((x i).truncate_step n)) 0 - integrated_counting_function v (fun i => C.step_chart_map (x i)) 0 ≤
      ∑ i, dist (x i) ((x i).truncate_step n) := by
    refine (le_abs_self _).trans ((weighted_sum_lipschitz hm' boolean_component_weight _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa [finite_strict_complete_distance.filtration_x.to_submodule_morphism_coe, dist_comm] using C.map_gen_x.projection_is_lipschitz_one.dist_le_mul (x i) ((x i).truncate_step n)
  filter_upwards [height_limit_bound_beta_zero hm boolean_component_weight hz weight_level_equals_N C hC (fun i => step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support (x i) n)
    (show 0 < ε / 3 by positivity)] with ϱ bounded
  have of_target : integrated_counting_function v (fun i => ϱ • z ⊞₂ x i) 0 - integrated_counting_function v (fun i => ϱ • z ⊞₂ (x i).truncate_step n) 0 ≤
      ∑ i, dist (x i) ((x i).truncate_step n) := by
    refine (le_abs_self _).trans ((weighted_sum_lipschitz hm boolean_component_weight _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa using shift_isometry (ϱ • z) (x i) (ϱ • z) ((x i).truncate_step n)
  have raise : integrated_counting_function v (fun i => ϱ • z ⊞₂ y i) β = integrated_counting_function v (fun i => ϱ • z ⊞₂ x i) 0 := by
    simp only [weighted_sum_shift hm boolean_component_weight _ β, x, add2_comm (ϱ • z), step_function_structure_entropy_decomposition_determinant.shift_join_commute]
  have h_integrated_counting_eq : integrated_counting_function v (fun i => C.step_chart_map (y i)) β = integrated_counting_function v (fun i => C.step_chart_map (x i)) 0 := weighted_sum_shift hm' boolean_component_weight _ β
  linarith
end

end entropy_decomposition_determinant
