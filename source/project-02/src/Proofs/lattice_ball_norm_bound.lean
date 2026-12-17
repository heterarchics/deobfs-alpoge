module

public import Proofs.valuation_step_function_energy
public import Proofs.shift_measure_integrability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations
open normed_smul_metric_space

variable {L : Type*} [valued_complete_lattice L] {x z : step_function_structure_entropy_decomposition_determinant L} {R ϑ : ℝ} {r : ℕ}

theorem zero_in_ball (hR : 0 ≤ R) : step_function_bounded_support_probabilistic_independence_bounds (0 : step_function_structure_entropy_decomposition_determinant L) R :=
  ⟨step_function_structure_entropy_decomposition_determinant.const_step_eq_top_le (neg_nonpos.2 hR), fun _ ha => step_function_structure_entropy_decomposition_determinant.const_step_eq_bot_gt (hR.trans_lt ha)⟩

theorem ball_norm_bound (hL : top_val L = 1) (hR : 0 ≤ R) (hx : step_function_bounded_support_probabilistic_independence_bounds x R) : norm_from_origin x ≤ R := by
  have := step_function_structure_entropy_decomposition_determinant.second_moment_bound_by_R hx.1 hx.2
  rw [hL, mul_one] at this
  exact (abs_le_of_sq_le_sq' this hR).2

theorem weight_valuation_le_one (hL : top_val L = 1) (S : L) : norm_from_origin (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) ≤ 1 := by
  have := step_function_structure_entropy_decomposition_determinant.val_le_top S
  rw [hL, ← step_function_structure_entropy_decomposition_determinant.norm_sq_of_L_eq_val, ← one_pow 2] at this
  exact (abs_le_of_sq_le_sq' this zero_le_one).2

theorem evaluation_bounded_by_norm (hL : top_val L = 1) (S : L) (x : step_function_structure_entropy_decomposition_determinant L) : |inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) x| ≤ norm_from_origin x :=
  (inner_le_norm_mul_norm_normed_cone_structure_2 _ _).trans (mul_le_of_le_one_left (norm_nonneg_normed_cone_structure_2 x) (weight_valuation_le_one hL S))

theorem abs_v_bounded_by_R (hL : top_val L = 1) (x : step_function_structure_entropy_decomposition_determinant L) : |x.step_mean| ≤ norm_from_origin x := by
  simpa [step_function_structure_entropy_decomposition_determinant.step_fun_top_equals_const_one, step_function_structure_entropy_decomposition_determinant.pairing_const_left] using evaluation_bounded_by_norm hL ⊤ x

theorem evaluation_step_decomposition (h_threshold_pos : 0 < ϑ) (hz : step_function_periodic_bounded z ϑ (r * ϑ)) (u : step_function_structure_entropy_decomposition_determinant L) :
    inner_product_form z u = -(r * ϑ) * u.step_mean + ϑ * ∑ v : Fin (2 * r), inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (z.step (((v : ℕ) + 1 - r) * ϑ))) u := by
  have finsupp_from_box := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * r)
    (a := fun k : ℕ => ((k : ℝ) - r) * ϑ) fun k _ => step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_2 z u _ _
  have chart_scheme : ∀ k : ℕ, ∫ a in ((k : ℝ) - r) * ϑ..(((k + 1 : ℕ) : ℝ) - r) * ϑ, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (z.step a)) u =
      ϑ * inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (z.step (((k : ℝ) + 1 - r) * ϑ))) u := fun k => by
    have le : ((k : ℝ) - r) * ϑ ≤ (((k + 1 : ℕ) : ℝ) - r) * ϑ := by push_cast; nlinarith
    rw [intervalIntegral.integral_congr_ae (g := fun _ => inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (z.step (((k : ℝ) + 1 - r) * ϑ))) u)
      (ae_of_all _ fun a ha => ?_), intervalIntegral.integral_const, smul_eq_mul]
    · push_cast; ring
    rw [Set.uIoc_of_le le] at ha
    have ceil : ⌈a / ϑ⌉ = (k : ℤ) + 1 - r := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ h_threshold_pos, div_le_iff₀ h_threshold_pos]
      push_cast at ha ⊢
      exact ⟨by linarith [ha.1], ha.2⟩
    rw [hz.1 a, ceil, mul_comm]
    push_cast
    rfl
  rw [step_function_structure_entropy_decomposition_determinant.integration_by_parts_step (by positivity) hz.2.1 hz.2.2, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => ϑ * inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (z.step (((k : ℝ) + 1 - r) * ϑ))) u),
    ← Finset.sum_congr rfl fun k _ => chart_scheme k, finsupp_from_box]
  congr 2 <;> push_cast <;> ring

theorem step_preserves_boundedness (h_threshold_pos : 0 < ϑ) (hz : step_function_bounded_support_probabilistic_independence_bounds z R) (hr : R ≤ r * ϑ) : step_function_periodic_bounded (z.is_unit_modulation ϑ 0 h_threshold_pos) ϑ (r * ϑ) := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp [mul_div_cancel_left₀ _ h_threshold_pos.ne']
  · have : -(r * ϑ) / ϑ = ((-r : ℤ) : ℝ) := by push_cast; field_simp
    rw [step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, sub_zero, this, Int.ceil_intCast, eq_top_iff, ← hz.1]
    exact z.anti (by push_cast; linarith)
  · refine hz.2 _ ?_
    have := Int.le_ceil (a / ϑ)
    rw [div_le_iff₀ h_threshold_pos] at this
    rw [sub_zero]
    linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations
