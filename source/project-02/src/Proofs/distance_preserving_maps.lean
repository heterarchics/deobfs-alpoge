module

public import Proofs.valuation_lattice_optimality

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

section h_section_17
variable {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (frame_derivative_formula : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

include frame_derivative_formula in
private theorem val_meet_bound (S T : L) : val (S ⊓ T) ≤ val (f S ⊓ f T) :=
  (frame_derivative_formula _).ge.trans (val_monotone_modular_lattice_metric_2 (f.mono.map_inf_le S T))

include frame_derivative_formula in
private theorem val_inf_step_sub_ineq (S : L) (y : step_function_structure_entropy_decomposition_determinant L) (b : ℝ) : val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  rw [frame_derivative_formula S]
  exact sub_le_sub_right (val_meet_bound f frame_derivative_formula _ _) _

private theorem dist_f_le (S : L) (y : step_function_structure_entropy_decomposition_determinant L) : inner_product_form (is_unit_of_is_unit_submodule S) y ≤ inner_product_form (is_unit_of_is_unit_submodule (f S)) (ball_map f frame_derivative_formula ht y) := by
  rw [meet_val_integral_formula, meet_val_integral_formula]
  exact integral_mono (meet_val_integrable _ _) (meet_val_integrable _ _) (val_inf_step_sub_ineq f frame_derivative_formula S y)

private theorem dist_step_f_ineq (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : inner_product_form (is_unit_of_is_unit_submodule (x.step a)) y - (if a ≤ 0 then y.step_mean else 0) ≤
    inner_product_form (is_unit_of_is_unit_submodule (f (x.step a))) (ball_map f frame_derivative_formula ht y) - if a ≤ 0 then (ball_map f frame_derivative_formula ht y).step_mean else 0 := by
  rw [map_mean_preserved]
  exact sub_le_sub_right (dist_f_le f frame_derivative_formula ht _ y) _

theorem f_preserves_dist_and (x y : step_function_structure_entropy_decomposition_determinant L) :
    inner_product_form x y ≤ inner_product_form (ball_map f frame_derivative_formula ht x) (ball_map f frame_derivative_formula ht y) ∧ norm_from_origin (ball_map f frame_derivative_formula ht x) = norm_from_origin x := by
  refine ⟨?_, (sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 (by rw [second_moment_eq_integral_sq, second_moment_eq_integral_sq, map_measure_preserved])⟩
  rw [bilinear_form_integral_formula, bilinear_form_integral_formula]
  exact integral_mono (step_difference_integrable_orthogonal_pair_lattice_steps_2 _ _) (step_difference_integrable_orthogonal_pair_lattice_steps_2 _ _) (dist_step_f_ineq f frame_derivative_formula ht x y)

private theorem val_inf_eq_when_dist_reversed {S : L} {y : step_function_structure_entropy_decomposition_determinant L} (h : inner_product_form (is_unit_of_is_unit_submodule (f S)) (ball_map f frame_derivative_formula ht y) ≤ inner_product_form (is_unit_of_is_unit_submodule S) y) (b : ℝ) :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [meet_val_integral_formula, meet_val_integral_formula] at h
  have ae := ae_eq_of_integral_le (meet_val_integrable S y) (meet_val_integrable (f S) (ball_map f frame_derivative_formula ht y))
    (.of_forall (val_inf_step_sub_ineq f frame_derivative_formula S y)) h
  refine eq_at_point_of_ae_eq_left_continuous (ae.mono fun c hc => ?_) (left_limit_continuity_of_val_step S y b)
    (left_limit_continuity_of_val_step (f S) (ball_map f frame_derivative_formula ht y) b)
  simpa only [frame_derivative_formula S, sub_left_inj] using hc

theorem eq_when_dist_reversed {x y : step_function_structure_entropy_decomposition_determinant L} (h : inner_product_form (ball_map f frame_derivative_formula ht x) (ball_map f frame_derivative_formula ht y) ≤ inner_product_form x y) :
    joint_step_measure (ball_map f frame_derivative_formula ht x) (ball_map f frame_derivative_formula ht y) = joint_step_measure x y := by
  rw [bilinear_form_integral_formula, bilinear_form_integral_formula] at h
  have ae := ae_eq_of_integral_le (step_difference_integrable_orthogonal_pair_lattice_steps_2 x y) (step_difference_integrable_orthogonal_pair_lattice_steps_2 (ball_map f frame_derivative_formula ht x) (ball_map f frame_derivative_formula ht y))
    (.of_forall (dist_step_f_ineq f frame_derivative_formula ht x y)) h
  refine pair_measure_unique _ _ fun a b => ?_
  rw [pair_measure_quadrant_formula]
  refine val_inf_eq_when_dist_reversed f frame_derivative_formula ht (eq_at_point_of_ae_eq_left_continuous (ae.mono fun c hc => ?_) (left_limit_continuity_of_step_function x y a)
    (left_limit_continuity_of_step_function (ball_map f frame_derivative_formula ht x) (ball_map f frame_derivative_formula ht y) a)).ge b
  simpa only [map_mean_preserved, sub_left_inj] using hc

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include frame_derivative_formula hi in
private theorem f_le_iff_le {a b : L} (h : f a ≤ f b) : a ≤ b :=
  valued_lattice.le_of_rel_nonpos_modular_lattice_metric_2 (by rw [valued_lattice.rel, ← frame_derivative_formula, ← frame_derivative_formula (a ⊓ b), hi, inf_eq_left.2 h, sub_self])

include hi in
theorem range_char : range (ball_map f frame_derivative_formula ht) = {y | ∀ a, y.step a ∈ range f} := by
  refine Subset.antisymm (by rintro _ ⟨x, rfl⟩ a; exact ⟨_, rfl⟩) fun y hy => ?_
  choose s hs using hy
  have inj : Function.Injective f := fun a b e => (f_le_iff_le f frame_derivative_formula hi e.le).antisymm (f_le_iff_le f frame_derivative_formula hi e.ge)
  have anti : Antitone s := fun a b hab => f_le_iff_le f frame_derivative_formula hi (by rw [hs, hs]; exact y.anti hab)
  have realized_L_lipschitz : ∀ A B : L, B ≤ A → val (f A) - val (f B) ≤ 1 * (val A - val B) :=
    fun A B _ => by rw [frame_derivative_formula, frame_derivative_formula, one_mul]
  have h_val_eq_step : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, frame_derivative_formula]
  have val_eq_M_val : top_val L = top_val L' := by rw [top_val, top_val, ← frame_derivative_formula, ht]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, step_function_structure_entropy_decomposition_determinant.ext (funext hs)⟩
  · have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', valued_complete_lattice.lipschitz_monotone_commutes_iInf_public f.mono realized_L_lipschitz dir]
    simp only [hs]
  · rw [valued_complete_lattice.lipschitz_monotone_commutes_iSup_public f.mono realized_L_lipschitz anti.directed_le, ht]
    simpa only [hs] using y.top
  · rw [valued_complete_lattice.lipschitz_monotone_commutes_iInf_public f.mono realized_L_lipschitz anti.directed_ge, map_bot_is_bot_orthogonal_pair_lattice_steps f frame_derivative_formula]
    simpa only [hs] using y.bot
  · simpa only [h_val_eq_step] using y.h_integrable_on
  · simpa only [h_val_eq_step, val_eq_M_val] using y.h_integrable_3
end h_section_17

section section_name_6
variable {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (C : ℝ)
  (frame_derivative_formula : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)

private theorem scaled_lipschitz (x y : step_function_structure_entropy_decomposition_determinant L) {r : ℝ} (hr : 0 ≤ r) :
    cross_rel (map_step_lipschitz f C frame_derivative_formula ht hb x) (map_step_lipschitz f C frame_derivative_formula ht hb y) r ≤ C * cross_rel x y r := by
  rw [cross_rel, cross_rel, ← integral_const_mul]
  refine integral_mono (rel_of_step_functions_integrable _ _ r hr) ((rel_of_step_functions_integrable x y r hr).const_mul C) fun a => ?_
  exact (sub_le_sub_left (val_monotone_modular_lattice_metric_2 (f.mono.map_inf_le _ _)) _).trans (frame_derivative_formula _ _ inf_le_left)

theorem dist_lipschitz_sqrt_C (x y : step_function_structure_entropy_decomposition_determinant L) : dist (map_step_lipschitz f C frame_derivative_formula ht hb x) (map_step_lipschitz f C frame_derivative_formula ht hb y) ≤ √C * dist x y := by
  have pos : 0 ≤ 2 * ∫ r in Ioi (0 : ℝ), (cross_rel x y r + cross_rel y x r) :=
    mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg
      (integral_nonneg fun _ => valued_lattice.rel_nonneg_modular_lattice_metric_2 _ _) (integral_nonneg fun _ => valued_lattice.rel_nonneg_modular_lattice_metric_2 _ _))
  rw [dist_integral_formula, dist_integral_formula, ← Real.sqrt_mul' _ pos, mul_left_comm, ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine setIntegral_mono_on ((integrable_on_positive_reals_of_pair_function _ _).add (integrable_on_positive_reals_of_pair_function _ _))
    (((integrable_on_positive_reals_of_pair_function x y).add (integrable_on_positive_reals_of_pair_function y x)).const_mul C) measurableSet_Ioi fun r hr => ?_
  rw [mul_add]
  exact add_le_add (scaled_lipschitz f C frame_derivative_formula ht hb x y (le_of_lt hr)) (scaled_lipschitz f C frame_derivative_formula ht hb y x (le_of_lt hr))

end section_name_6

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
