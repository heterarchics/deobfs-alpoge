module
public import Proofs.submodule_rank_bounds
public import Proofs.step_function_integral_3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space matrix_rank_step_function
universe u

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ}

theorem shifted_family_is_valid (boolean_component_weight : has_standard_column_property v) (y : κ → M.F) (β : κ → ℝ) :
    step_function_props fun b => weighted_sup_of_submodules v fun i => (y i).step (b - β i) := by
  simpa only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate] using
    step_function_structure_entropy_decomposition_determinant.monotone_map_preserves_continuity (rank_monotone_in_submodules (M := M) v) (rank_full_implies_surjective boolean_component_weight) (total_rank_bot v)
    (fun U V h => norm_diff_bound_by_size_diff v U V h) fun i => (y i).translate_step (β i)

def step_subobject (boolean_component_weight : has_standard_column_property v) (y : κ → M.F) (β : κ → ℝ) : step_function_structure_entropy_decomposition_determinant (M.Sub ρ) :=
  step_function_structure_entropy_decomposition_determinant.of_exists_and_bound (fun b => weighted_sup_of_submodules v fun i => (y i).step (b - β i)) (shifted_family_is_valid boolean_component_weight y β)

theorem step_subobject_eval (boolean_component_weight : has_standard_column_property v) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (step_subobject boolean_component_weight y β).step b = weighted_sup_of_submodules v fun i => (y i).step (b - β i) := rfl

theorem shifted_step_le_submodule_iff (boolean_component_weight : has_standard_column_property v) {y : κ → M.F} {β : κ → ℝ} {b : ℝ} {S : M.Sub ρ} :
    (step_subobject boolean_component_weight y β).step b ≤ S ↔ ∀ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun j => (v j i : K)) ((y i).step (b - β i)) ≤ S := by
  rw [step_subobject_eval]
  exact ⟨fun h i => (column_rank_leq_total v _ i).trans h, total_rank_le_of_columns⟩

omit [DecidableEq ρ] in
theorem entropy_sub_fintype_card (hm : M.lift_sum_formula = 1) : lift_sum_formula (M.Sub ρ) = Fintype.card ρ := by
  classical
  have top : weighted_sup_of_submodules (1 : Matrix ρ ρ ℤ) (fun _ => (⊤ : M.Sub Unit)) = ⊤ :=
    rank_eq_top_of_unit_columns fun j => ⟨j, rfl, fun j' => Matrix.one_apply⟩
  change finite_strict_complete_distance.theta_log_map (⊤ : M.Sub ρ) = _
  rw [← top, identity_matrix_map_norm_sum, show finite_strict_complete_distance.theta_log_map (⊤ : M.Sub Unit) = 1 from hm, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

theorem volume_function_step_formula (hm : M.lift_sum_formula = 1) (boolean_component_weight : has_standard_column_property v) (y : κ → M.F) (β : κ → ℝ) :
    counting_function_with_offset v y β = fun b => val ((step_subobject boolean_component_weight y β).step b) - if b < 0 then lift_sum_formula (M.Sub ρ) else 0 := by
  funext b
  rw [counting_function_with_offset, step_subobject_eval, entropy_sub_fintype_card hm]
  rfl

theorem eq_shifted_step_val (hm : M.lift_sum_formula = 1) (boolean_component_weight : has_standard_column_property v) (y : κ → M.F) (β : κ → ℝ) :
    integrated_counting_function v y β = (step_subobject boolean_component_weight y β).step_mean := by
  rw [integrated_counting_function, step_function_structure_entropy_decomposition_determinant.as_integral_orthogonal_pair_lattice_steps, volume_function_step_formula hm boolean_component_weight]

theorem shifted_family_translation_invariance (boolean_component_weight : has_standard_column_property v) (y : κ → M.F) (β : κ → ℝ) (c : ℝ) :
    step_subobject boolean_component_weight y (fun i => β i + c) = (step_subobject boolean_component_weight y β).translate_step c := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun b => ?_)
  rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_subobject_eval, step_subobject_eval]
  congr 1
  funext i
  rw [sub_add_eq_sub_sub, sub_right_comm]

theorem shifted_family_scalar_compat (boolean_component_weight : has_standard_column_property v) (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    step_subobject boolean_component_weight (fun i => ξ • y i) (fun i => ξ * β i) = ξ • step_subobject boolean_component_weight y β := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun b => ?_)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, step_subobject_eval, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, NNReal.coe_zero, zero_mul, sub_zero]
    split_ifs
    · exact rank_full_implies_surjective (M := M) boolean_component_weight
    · exact total_rank_bot (M := M) v
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hξ, step_subobject_eval, step_subobject_eval]
    congr 1
    funext i
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hξ]
    congr 1
    field_simp

theorem shifted_family_convex_subadditivity (boolean_component_weight : has_standard_column_property v) (y : κ → M.F) (β β' : κ → ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : (s : ℝ) + t = 1) (c : ℝ) : (step_subobject boolean_component_weight y fun i => s * β i + t * β' i).step c ≤
      (s • step_subobject boolean_component_weight y β ⊞₂ t • step_subobject boolean_component_weight y β').step c := by
  rw [step_function_structure_entropy_decomposition_determinant.add_step_in_D]
  refine le_iInf₂ fun c' hc' =>
    ((step_subobject boolean_component_weight y _).anti (le_of_lt hc')).trans ((shifted_step_le_submodule_iff boolean_component_weight).2 fun i => ?_)
  set w := c' - (s * β i + t * β' i) with hw
  have col : ∀ (γ : κ → ℝ) (b : ℝ), b - γ i = w →
      matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun j => (v j i : K)) ((y i).step w) ≤ (step_subobject boolean_component_weight y γ).step b :=
    fun γ b e => e ▸ (shifted_step_le_submodule_iff boolean_component_weight).1 le_rfl i
  have e : c' - s * (w + β i) = t * (w + β' i) := by linear_combination -hw - w * hst
  refine le_iSup_of_le (s * (w + β i)) (le_inf ?_ ?_)
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hs, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hs)]
    exact col β _ (add_sub_cancel_right w _)
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht, e, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)]
    exact col β' _ (add_sub_cancel_right w _)

end entropy_decomposition_determinant
