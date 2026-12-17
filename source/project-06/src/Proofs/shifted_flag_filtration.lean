module

public import Proofs.witt_submodule_filtration
public import Proofs.step_function_infimum
public import Proofs.height_scaling_limits

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub normed_smul_metric_space

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι : Type} [Fintype ι]
namespace filtration_x
variable (C : M.filtration_x)

theorem rank_decomposition_filtration_chain_constructions (S : Fin C.n → M.Sub ι) :
    log_cubed_bound (M := C.full_step_window_sub) (C.canonical_chain S) = ∑ j, (log_cubed_bound (S j ⊓ C.up ι j) - log_cubed_bound (S j ⊓ C.low ι j)) := by
  simp only [rank_prod_formula, measure_cell_eq_real_measure]

theorem rank_monotonicity_bound_filtration_chain_constructions {S S' : Fin C.n → M.Sub ι} (h : ∀ j, S' j ≤ S j) :
    log_cubed_bound (M := C.full_step_window_sub) (C.canonical_chain S) - log_cubed_bound (M := C.full_step_window_sub) (C.canonical_chain S') ≤ ∑ j, (log_cubed_bound (S j) - log_cubed_bound (S' j)) := by
  rw [rank_decomposition_filtration_chain_constructions, rank_decomposition_filtration_chain_constructions, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h₁ := valued_lattice.inf_val_difference_bound (C.up ι j) (h j)
  have h₂ := rank_mono_x (inf_le_inf_right (C.low ι j) (h j))
  simp only [val_unfold, inf_comm (C.up ι j)] at h₁
  linarith

theorem shifted_step_meets_condition (c : Fin C.n → ℝ) (y : M.F) :
    step_function_props (L := C.full_step_window_sub.Sub Unit) fun a => C.canonical_chain fun j => y.step (a + c j) := by
  refine step_function_structure_entropy_decomposition_determinant.step_function_properties_from_valuation_bounds (fun j => y.is_unit_translation (-c j))
    (fun a b h => C.prod_mono_2 fun j => C.cell_monotone_ae j (y.anti (by linarith)))
    (fun a b h => ?_) (fun a => ?_) fun a => ?_
  · simpa [val_unfold] using C.rank_monotonicity_bound_filtration_chain_constructions fun j => y.anti (by linarith : a + c j ≤ b + c j)
  · simpa [val_unfold, C.prod_bot_of_low, val_bot_eq_zero_matroid_filtration_valuation] using
      C.rank_monotonicity_bound_filtration_chain_constructions (S := fun j => y.step (a + c j)) (S' := fun _ => ⊥) fun j => bot_le
  · simpa [val_unfold, C.prod_top_of_univ, entropy_decomposition_determinant.top_val] using
      C.rank_monotonicity_bound_filtration_chain_constructions (S' := fun j => y.step (a + c j)) (S := fun _ => ⊤) fun j => le_top

def shift_label (c : Fin C.n → ℝ) (y : M.F) : C.full_step_window_sub.F := step_function_structure_entropy_decomposition_determinant.of_fintype_sum _ (C.shifted_step_meets_condition c y)
theorem shifted_flag_step_evaluation (c : Fin C.n → ℝ) (y : M.F) (a : ℝ) : (C.shift_label c y).step a = C.canonical_chain fun j => y.step (a + c j) := rfl
theorem zero_shift_step_identity (y : M.F) (a : ℝ) : (C.step_chart_map y).step a = C.filtration_order_embedding Unit (y.step a) := rfl
theorem zero_shift_leq_id (y : M.F) : C.shift_label 0 y = C.step_chart_map y := by
  ext1
  funext a
  simp [shifted_flag_step_evaluation, zero_shift_step_identity, diag_eq_prod_const]
theorem contraction_commutes_with_smul (t : ℝ≥0) (y : M.F) : C.step_chart_map (t • y) = t • C.step_chart_map y := step_function_structure_entropy_decomposition_determinant.projection_smul _ _ _ t y
theorem contraction_preserves_first_component (y : M.F) : (C.step_chart_map y).step_mean = y.step_mean := step_function_structure_entropy_decomposition_determinant.map_mean_preserved _ _ _ y
theorem contraction_preserves_second_component (y : M.F) : (C.step_chart_map y).C_measure_equals = y.C_measure_equals := step_function_structure_entropy_decomposition_determinant.map_measure_preserved _ _ _ y
theorem contraction_preserves_measure (y : M.F) : poly_resultant (C.step_chart_map y) = poly_resultant y := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ y y).2
theorem contraction_is_lipschitz (y y' : M.F) : dist (C.step_chart_map y) (C.step_chart_map y') ≤ dist y y' := by
  simpa [step_chart_map] using (step_function_structure_entropy_decomposition_determinant.projection_lipschitz_one _ _ _).dist_le_mul y y'

def step_three (c : Fin C.n → ℝ) : ℝ := ∑ j, c j * (log_cubed_bound (C.up Unit j) - log_cubed_bound (C.low Unit j))

private theorem step_correction_first_component_formula (c : Fin C.n → ℝ) (y : M.F) : (C.shift_label c y).step_mean =
    ∑ j, (inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (C.up Unit j)) y - inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (C.low Unit j)) y) - C.step_three c := by
  have hm : entropy_decomposition_determinant.top_val (C.full_step_window_sub.Sub Unit) = ∑ j, (log_cubed_bound (C.up Unit j) - log_cubed_bound (C.low Unit j)) := by
    rw [entropy_decomposition_determinant.top_val, ← C.prod_top_of_univ (S := fun _ => ⊤) fun _ => le_top, val_unfold, rank_decomposition_filtration_chain_constructions]
    simp only [top_inf_eq]
  have int := fun (S : M.Sub Unit) j => step_function_structure_entropy_decomposition_determinant.meet_val_integrable S (y.is_unit_translation (-c j))
  have e : ∀ a, val ((C.shift_label c y).step a) - (if a ≤ 0 then entropy_decomposition_determinant.top_val (C.full_step_window_sub.Sub Unit) else 0) =
      ∑ j, ((val (C.up Unit j ⊓ (y.is_unit_translation (-c j)).step a) - if a ≤ 0 then val (C.up Unit j) else 0) -
        (val (C.low Unit j ⊓ (y.is_unit_translation (-c j)).step a) - if a ≤ 0 then val (C.low Unit j) else 0)) := fun a => by
    rw [shifted_flag_step_evaluation, val_unfold, rank_decomposition_filtration_chain_constructions, hm]
    simp only [val_unfold, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, sub_neg_eq_add, inf_comm (y.step _)]
    split_ifs
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [sub_zero]
  rw [step_function_structure_entropy_decomposition_determinant.integral_representation_of_value]
  simp only [e]
  rw [integral_finsetSum _ fun j _ => by exact (int _ j).sub (int _ j), step_three, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sub (int _ j) (int _ j), ← step_function_structure_entropy_decomposition_determinant.meet_val_integral_formula, ← step_function_structure_entropy_decomposition_determinant.meet_val_integral_formula, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left,
    step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val, step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val, val_unfold, val_unfold]
  ring

theorem step_correction_first_component_simplified (c : Fin C.n → ℝ) (y : M.F) : (C.shift_label c y).step_mean = y.step_mean - C.step_three c := by
  have h := C.step_correction_first_component_formula 0 y
  rw [zero_shift_leq_id, contraction_preserves_first_component] at h
  rw [step_correction_first_component_formula, h]
  simp [step_three]

theorem equiv_add_x (c c' : Fin C.n → ℝ) {y z : M.F}
    (h : ∀ j a b, C.stab_sup_pi j (y.step a) ⊓ C.stab_sup_pi j (z.step b) ≤ C.stab_sup_pi j (y.step a ⊓ z.step b)) :
    C.shift_label c y ⊞₂ C.shift_label c' z = C.shift_label (c + c') (y ⊞₂ z) := by
  refine step_function_structure_entropy_decomposition_determinant.binary_op_characterization (fun a b => ?_) (le_of_eq ?_)
  · rw [shifted_flag_step_evaluation, shifted_flag_step_evaluation, shifted_flag_step_evaluation, prod_inf_x, ← C.prod_id_x fun j => (y ⊞₂ z).step _]
    refine C.prod_mono_2 fun j => C.cell_monotone_ae j ((h j _ _).trans (C.cell_monotone_ae j ?_))
    rw [show a + b + (c + c') j = a + c j + (b + c' j) by rw [Pi.add_apply]; ring]
    exact step_function_structure_entropy_decomposition_determinant.step_infimum_bounded_by_sum_step y z _ _
  · simp only [step_correction_first_component_simplified, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_three, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

theorem step_correction_additive_at_zero (c c' : Fin C.n → ℝ) (y : M.F) : C.shift_label c 0 ⊞₂ C.shift_label c' y = C.shift_label (c + c') y := by
  rw [C.equiv_add_x c c', midpoint_zero_left]
  intro j a b
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
  split_ifs
  · rw [top_inf_eq]; exact inf_le_right
  · rw [bot_inf_eq]; exact inf_le_left

theorem step_correction_is_lipschitz (c : Fin C.n → ℝ) (y y' : M.F) : dist (C.shift_label c y) (C.shift_label c y') ≤ dist y y' := by
  have e : ∀ y, C.shift_label c y = C.shift_label c 0 ⊞₂ C.step_chart_map y := fun y => by rw [← zero_shift_leq_id, step_correction_additive_at_zero, add_zero]
  rw [e y, e y']
  exact (shift_isometry _ _ _ _).trans (by simpa using C.contraction_is_lipschitz y y')

theorem step_correction_vanishes {c : Fin C.n → ℝ} {z : M.F} (h : ∀ j a, a ≤ c j → C.c j.castSucc ≤ z.step a)
    (h' : ∀ j a, c j < a → z.step a ≤ C.c j.succ) : C.shift_label c z = 0 := by
  ext1
  funext a
  rw [shifted_flag_step_evaluation, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
  split_ifs with ha
  · exact C.prod_top_of_univ fun j => (sub_pow_unit_eq_id _).trans_le (h j _ (by linarith))
  · exact C.prod_bot_of_low fun j => (h' j _ (by linarith [not_le.1 ha])).trans_eq (sub_pow_unit_eq_id _).symm

end filtration_x

theorem approximation_by_step_correction (V : M.F) {η : ℝ} (hη : 0 < η) : ∃ (C : M.filtration_x) (c : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ poly_resultant (C.shift_label c V) ≤ η := by
  obtain ⟨n, hn⟩ := ((step_function_structure_entropy_decomposition_determinant.truncation_converges_orthogonal_pair_lattice_steps V).eventually_lt_const (half_pos hη)).exists
  have hm : 0 < √(entropy_decomposition_determinant.top_val (M.Sub Unit)) + 1 := by positivity
  set δ := η / 2 / (√(entropy_decomposition_determinant.top_val (M.Sub Unit)) + 1) with h_delta_prime_bound
  have hδ : 0 < δ := by positivity
  set Z := (V.is_unit_dilation n).is_unit_modulation δ 0 hδ with morphism_evaluation_at_points
  have of_target : dist V Z ≤ η := by
    have h₁ := dist_triangle V (V.is_unit_dilation n) Z
    have h₂ := step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound (θ := 0) hδ (V.is_unit_dilation n)
    have h₃ : δ * √(entropy_decomposition_determinant.top_val (M.Sub Unit)) ≤ η / 2 := by
      rw [h_delta_prime_bound, div_mul_eq_mul_div, div_le_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
    linarith
  have step : ∀ a, Z.step a = (V.is_unit_dilation n).step (δ * ⌈a / δ⌉) := fun a => by simp [morphism_evaluation_at_points]
  have clamped_quantized_step : ∀ k : ℤ, Z.step (δ * k) = (V.is_unit_dilation n).step (δ * k) := fun k => by
    rw [step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  obtain ⟨r, hr⟩ := exists_nat_ge ((n : ℝ) / δ)
  rw [div_le_iff₀ hδ] at hr
  let C : M.filtration_x :=
    { n := 2 * r + 1
      c j := Z.step (δ * ((j : ℤ) - r : ℤ))
      anti i j h := Z.anti (by have : (i : ℕ) ≤ j := h; gcongr)
      first := by
        rw [clamped_quantized_step]
        exact (step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support V n).low _ (by simp; linarith)
      last := by
        rw [clamped_quantized_step]
        exact (step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support V n).high _ (by simp; linarith) }
  refine ⟨C, fun j => δ * ((j : ℤ) - r : ℤ), fun j => ?_, ?_⟩
  · change Z.step _ = ⊤ ∨ Z.step _ = ⊥ ∨ ∃ a, Z.step _ = V.step a
    rw [clamped_quantized_step, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  · rw [poly_resultant, ← C.step_correction_vanishes (z := Z) (fun j a ha => Z.anti ha) fun j a ha => ?_]
    · exact (C.step_correction_is_lipschitz _ _ _).trans of_target
    · change Z.step a ≤ Z.step (δ * (((j : ℕ) + 1 : ℕ) - r : ℤ))
      rw [clamped_quantized_step, step]
      refine (V.is_unit_dilation n).anti (mul_le_mul_of_nonneg_left (Int.cast_le.2 ?_) hδ.le)
      have : ((j : ℤ) - r : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by rwa [lt_div_iff₀' hδ])
      push_cast
      omega

end finite_strict_complete_distance
end entropy_decomposition_determinant
