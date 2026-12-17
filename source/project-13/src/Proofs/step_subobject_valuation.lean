module

public import Proofs.matrix_rank_step_function
public import Proofs.path_step_valuation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space matrix_rank_step_function
universe u

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ}

theorem step_finite_sup (boolean_component_weight : has_standard_column_property v) (y : κ → M.F) (β : κ → ℝ) :
    step_function_props fun b => weighted_sup_of_submodules v fun i => (y i).step (b - β i) :=
  step_function_structure_entropy_decomposition_determinant.submodular_composition_integrable (total_rank_monotone v) (total_rank_top_of_full_rank boolean_component_weight) (total_rank_bot v) (matrix_weight_monotone_subtraction v)
    fun i => (y i).is_unit_translation (β i)

def step_subobject (boolean_component_weight : has_standard_column_property v) (y : κ → M.F) (β : κ → ℝ) : step_function_structure_entropy_decomposition_determinant (M.Sub ρ) :=
  step_function_structure_entropy_decomposition_determinant.of_fintype_sum (fun b => weighted_sup_of_submodules v fun i => (y i).step (b - β i)) (step_finite_sup boolean_component_weight y β)

theorem step_subobject_eval (boolean_component_weight : has_standard_column_property v) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (step_subobject boolean_component_weight y β).step b = weighted_sup_of_submodules v fun i => (y i).step (b - β i) := rfl

theorem step_subobject_le_iff (boolean_component_weight : has_standard_column_property v) {y : κ → M.F} {β : κ → ℝ} {b : ℝ} {S : M.Sub ρ} :
    (step_subobject boolean_component_weight y β).step b ≤ S ↔ ∀ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun j => (v j i : K)) ((y i).step (b - β i)) ≤ S :=
  iSup_le_iff

omit [DecidableEq ρ] in
theorem sub_rank_eq_card (hm : M.top_val = 1) : top_val (M.Sub ρ) = Fintype.card ρ := by
  rw [← mul_one (Fintype.card ρ : ℝ), ← hm]
  exact finite_strict_complete_distance.val_top_formula

theorem step_count_formula (hm : M.top_val = 1) (boolean_component_weight : has_standard_column_property v) (y : κ → M.F) (β : κ → ℝ) :
    counting_function_with_offset v y β = fun b => val ((step_subobject boolean_component_weight y β).step b) - if b < 0 then top_val (M.Sub ρ) else 0 := by
  rw [sub_rank_eq_card hm]
  rfl

theorem support_eq_step_subobject (hm : M.top_val = 1) (boolean_component_weight : has_standard_column_property v) (y : κ → M.F) (β : κ → ℝ) :
    integrated_counting_function v y β = (step_subobject boolean_component_weight y β).step_mean := by
  rw [integrated_counting_function, step_count_formula hm boolean_component_weight, step_function_structure_entropy_decomposition_determinant.value_equals_integral_of_step]

theorem step_subobject_shift (boolean_component_weight : has_standard_column_property v) (y : κ → M.F) (β : κ → ℝ) (c : ℝ) :
    step_subobject boolean_component_weight y (fun i => β i + c) = (step_subobject boolean_component_weight y β).is_unit_translation c := by
  ext1
  funext b
  simp only [step_subobject_eval, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, sub_sub, add_comm c]

theorem step_subobject_smul (boolean_component_weight : has_standard_column_property v) (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    step_subobject boolean_component_weight (fun i => ξ • y i) (fun i => ξ * β i) = ξ • step_subobject boolean_component_weight y β := by
  ext1
  funext b
  rcases eq_or_ne ξ 0 with rfl | h
  · simp only [step_subobject_eval, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, NNReal.coe_zero, zero_mul, sub_zero, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
    split_ifs
    exacts [total_rank_top_of_full_rank boolean_component_weight, total_rank_bot v]
  · simp only [step_subobject_eval, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div h, sub_div, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 h)]

theorem step_subobject_convex_bound (boolean_component_weight : has_standard_column_property v) (y : κ → M.F) (β β' : κ → ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : (s : ℝ) + t = 1) (c : ℝ) : (step_subobject boolean_component_weight y fun i => s * β i + t * β' i).step c ≤
      (s • step_subobject boolean_component_weight y β ⊞₂ t • step_subobject boolean_component_weight y β').step c := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs.bot_lt
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht.bot_lt
  rw [step_function_structure_entropy_decomposition_determinant.add_step]
  refine le_iInf₂ fun c' hc' => (step_subobject_le_iff boolean_component_weight).2 fun i => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = c - (s * β i + t * β' i) := ⟨_, rfl⟩
  rw [← ha]
  refine le_iSup_of_le (s * (a + β i)) (le_inf ?_ ?_)
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hs, mul_div_cancel_left₀ _ hs'.ne']
    simpa only [add_sub_cancel_right] using (step_subobject_le_iff boolean_component_weight (y := y) (β := β) (b := a + β i)).1 le_rfl i
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div ht]
    refine le_trans (matroid_structure_entropy_decomposition_determinant_2.Sub.valuation_mono_sub _ ((y i).anti ?_)) ((step_subobject_le_iff boolean_component_weight).1 le_rfl i)
    have e : c = s * (a + β i) + t * (a + β' i) := by linear_combination -ha - a * hst
    rw [sub_le_iff_le_add, div_le_iff₀ ht']
    linarith [Set.mem_Iio.1 hc']

end entropy_decomposition_determinant
