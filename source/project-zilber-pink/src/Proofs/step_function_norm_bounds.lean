module

public import Proofs.step_function_energy
public import Proofs.joint_measure_shifts

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations
open normed_smul_metric_space

variable {L : Type*} [valued_complete_lattice L] {x z : step_function_structure_entropy_decomposition_determinant L} {R ϑ : ℝ} {r : ℕ}

theorem zero_is_bounded_equidistribution_approximation (hR : 0 ≤ R) : step_function_threshold_probabilistic_independence_bounds (0 : step_function_structure_entropy_decomposition_determinant L) R :=
  ⟨by rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]; exact ite_eq_left (by linarith),
    fun a ha => by rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]; exact ite_eq_right (not_le.2 (by linarith))⟩

theorem bound_implies_norm_leq (hL : lift_sum_formula L = 1) (hR : 0 ≤ R) (hx : step_function_threshold_probabilistic_independence_bounds x R) : p_adic_norm_formula x ≤ R := by
  have h := step_function_structure_entropy_decomposition_determinant.step_bounded_by_radius hx.1 hx.2
  rw [hL, mul_one] at h
  nlinarith [norm_nonneg_normed_cone_structure_3 x]

theorem unit_norm_leq_one (hL : lift_sum_formula L = 1) (S : L) : p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv S) ≤ 1 := by
  nlinarith [step_function_structure_entropy_decomposition_determinant.step_second_moment_eq_val S, valued_complete_lattice.val_le_diameter S, norm_nonneg_normed_cone_structure_3 (step_function_structure_entropy_decomposition_determinant.lift_equiv S)]

theorem evaluation_bounded_by_norm (hL : lift_sum_formula L = 1) (S : L) (x : step_function_structure_entropy_decomposition_determinant L) : |fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv S) x| ≤ p_adic_norm_formula x :=
  (inner_le_norm_mul_norm_normed_cone_structure_3 _ _).trans (mul_le_of_le_one_left (norm_nonneg_normed_cone_structure_3 x) (unit_norm_leq_one hL S))

theorem absolute_value_leq_norm (hL : lift_sum_formula L = 1) (x : step_function_structure_entropy_decomposition_determinant L) : |x.step_mean| ≤ p_adic_norm_formula x := by
  have h := evaluation_bounded_by_norm hL ⊤ x
  rwa [step_function_structure_entropy_decomposition_determinant.step_top_eq_const_one, step_function_structure_entropy_decomposition_determinant.pairing_const_left, one_mul] at h

theorem step_function_identity_lattice_element_bounds_and_evaluations (h_threshold_pos : 0 < ϑ) (hz : step_function_periodic_bounded z ϑ (r * ϑ)) (u : step_function_structure_entropy_decomposition_determinant L) :
    fin_sum_inclusion z u = -(r * ϑ) * u.step_mean
      + ϑ * ∑ v : Fin (2 * r), fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (z.step (((v : ℕ) + 1 - r) * ϑ))) u := by
  obtain ⟨hm, h₁, h₂⟩ := hz
  rw [step_function_structure_entropy_decomposition_determinant.step_integral_formula_orthogonal_pair_lattice_steps_2 (by positivity) h₁ h₂ u]
  congr 1
  have span_power (k : ℕ) : ∫ a in ((k : ℝ) - r) * ϑ..((k : ℝ) + 1 - r) * ϑ, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (z.step a)) u
      = ϑ * fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (z.step (((k : ℝ) + 1 - r) * ϑ))) u := by
    rw [intervalIntegral.integral_congr_ae
      (g := fun _ => fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (z.step (((k : ℝ) + 1 - r) * ϑ))) u),
      intervalIntegral.integral_const, smul_eq_mul]
    · ring
    refine Filter.Eventually.of_forall fun a ha => ?_
    rw [Set.uIoc_of_le (by linarith)] at ha
    have hc : ⌈a / ϑ⌉ = (k : ℤ) + 1 - r := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ h_threshold_pos, div_le_iff₀ h_threshold_pos]
      push_cast
      constructor <;> linarith [ha.1, ha.2]
    rw [hm a, hc]
    push_cast
    ring_nf
  have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun k : ℕ => ((k : ℝ) - r) * ϑ) (n := 2 * r) (f := fun a => fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (z.step a)) u)
    fun k _ => step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_3 z u _ _
  push_cast at hs
  rw [show (0 - (r : ℝ)) * ϑ = -(r * ϑ) by ring, show (2 * (r : ℝ) - r) * ϑ = r * ϑ by ring] at hs
  rw [← hs, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k => ϑ * fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (z.step (((k : ℝ) + 1 - r) * ϑ))) u)]
  exact Finset.sum_congr rfl fun k _ => span_power k

theorem step_preserves_bound (h_threshold_pos : 0 < ϑ) (hz : step_function_threshold_probabilistic_independence_bounds z R) (hr : R ≤ r * ϑ) :
    step_function_periodic_bounded (z.quantize_step ϑ 0 h_threshold_pos) ϑ (r * ϑ) := by
  simp only [step_function_periodic_bounded, step_function_threshold_probabilistic_independence_bounds, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, sub_zero, zero_add]
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [mul_div_assoc, show ϑ * (⌈a / ϑ⌉ / ϑ) = (⌈a / ϑ⌉ : ℝ) by field_simp, Int.ceil_intCast]
  · rw [show -(r * ϑ) / ϑ = ((-(r : ℤ) : ℤ) : ℝ) by push_cast; field_simp, Int.ceil_intCast]
    exact top_unique (hz.1 ▸ z.anti (by push_cast; linarith))
  · exact hz.2 _ (by linarith [(div_le_iff₀' h_threshold_pos).1 (Int.le_ceil (a / ϑ))])

end entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations
