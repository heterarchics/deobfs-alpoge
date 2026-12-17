module

public import Proofs.step_integral_convergence
public import Proofs.character_integral_properties

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice
variable {L : Type*} [valued_complete_lattice L] {χ ψ : L → ℝ} {x y : step_function_structure_entropy_decomposition_determinant L}

def step_character_difference (χ : L → ℝ) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : ℝ := χ (x.step a) - if a ≤ 0 then χ ⊤ else 0

theorem equals_integral_of_step_difference (int : Integrable (step_character_difference χ x)) : degree_integral_orthogonal_pair_lattice_steps χ x = ∫ a, step_character_difference χ x a :=
  integral_formula_for int

theorem at_zero_is_zero_orthogonal_pair_lattice_steps_2 (h₀ : χ ⊥ = 0) : degree_integral_orthogonal_pair_lattice_steps χ (0 : step_function_structure_entropy_decomposition_determinant L) = 0 := by rw [← step_fun_bot_equals_zero, integral_of_bottom_zero_eq_eval h₀, h₀]

theorem linear_in_character (c : ℝ) (χ : L → ℝ) (x : step_function_structure_entropy_decomposition_determinant L) : degree_integral_orthogonal_pair_lattice_steps (fun S => c * χ S) x = c * degree_integral_orthogonal_pair_lattice_steps χ x := by
  simp only [degree_integral_orthogonal_pair_lattice_steps, ← mul_sub, integral_const_mul, mul_add]

private theorem integral_scaling_invariant_set_orthogonal_pair_lattice_steps_2 {s : Set ℝ} (hs : MeasurableSet s) {t : ℝ} (ht : 0 < t)
    (upper_range_set_is_closed : ∀ a, a / t ∈ s ↔ a ∈ s) (f : ℝ → ℝ) : ∫ a in s, f (a / t) = t * ∫ a in s, f a := by
  classical
  rw [← integral_indicator hs, ← integral_indicator hs, ← smul_eq_mul, ← abs_of_pos ht,
    ← Measure.integral_comp_div, abs_of_pos ht]
  exact integral_congr_ae (.of_forall fun a => by simp only [indicator_apply, upper_range_set_is_closed])

theorem homogeneous_orthogonal_pair_lattice_steps (h₀ : χ ⊥ = 0) (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : degree_integral_orthogonal_pair_lattice_steps χ (t • x) = t * degree_integral_orthogonal_pair_lattice_steps χ x := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, at_zero_is_zero_orthogonal_pair_lattice_steps_2 h₀, NNReal.coe_zero, zero_mul]
  have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  simp only [degree_integral_orthogonal_pair_lattice_steps, smul_step_eq_step_div ht, mul_add]
  rw [integral_scaling_invariant_set_orthogonal_pair_lattice_steps_2 measurableSet_Ioi pos (fun a => by simp [div_pos_iff_of_pos_right pos])
      fun a => χ (x.step a),
    integral_scaling_invariant_set_orthogonal_pair_lattice_steps_2 measurableSet_Iic pos (fun a => by simp [div_le_iff₀ pos]) fun a => χ (x.step a) - χ ⊤]

theorem lintegral_step_scaling_orthogonal_pair_lattice_steps_2 {ε : L → ℝ≥0∞} (h₀ : ε ⊥ = 0) (h₁ : ε ⊤ = 0) (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) :
    ∫⁻ a, ε ((t • x).step a) = t * ∫⁻ a, ε (x.step a) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [zero_step_eq_ite, apply_ite ε, h₀, h₁]
  have ht' : (t : ℝ)⁻¹ ≠ 0 := by simpa
  have := lintegral_map_equiv (μ := volume) (fun a => ε (x.step a)) (MeasurableEquiv.mulRight₀ _ ht')
  rw [MeasurableEquiv.coe_mulRight₀, Real.map_volume_mul_right ht', lintegral_smul_measure, inv_inv,
    abs_of_nonneg t.coe_nonneg, ENNReal.ofReal_coe_nnreal, smul_eq_mul] at this
  simp only [smul_step_eq_step_div ht, div_eq_mul_inv, this]

theorem lipschitz_bound_via_integral {C : ℝ} (hC : 0 ≤ C) (realized_L_lipschitz : ∀ S T, χ S - χ T ≤ C * join_meet_val_diff S T)
    (hx : Integrable (step_character_difference χ x)) (hy : Integrable (step_character_difference χ y)) :
    degree_integral_orthogonal_pair_lattice_steps χ x - degree_integral_orthogonal_pair_lattice_steps χ y ≤ C * √(top_val L) * dist x y := by
  rw [equals_integral_of_step_difference hx, equals_integral_of_step_difference hy, ← integral_sub hx hy, mul_assoc]
  refine (integral_mono (hx.sub hy) ((integral_distance_bound x y).1.const_mul C) fun a => ?_).trans ?_
  · simpa only [Pi.sub_apply, step_character_difference, sub_sub_sub_cancel_right] using realized_L_lipschitz _ _
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_distance_bound x y).2 hC

theorem _root_.entropy_decomposition_determinant.valued_lattice.abs_bound_implies_one_sided {C : ℝ} (lipschitz_from_holder : ∀ S T, T ≤ S → |χ S - χ T| ≤ C * (val S - val T))
    (S T : L) : χ S - χ T ≤ C * join_meet_val_diff S T := by
  have h₁ := (abs_le.1 (lipschitz_from_holder S (S ⊓ T) inf_le_left)).2
  have h₂ := (abs_le.1 (lipschitz_from_holder T (S ⊓ T) inf_le_right)).1
  rw [val_pair_formula]
  linarith

theorem integrable_of_domination {lo hi : ℝ → ℝ} (lp_element_measurable : Measurable fun a => χ (x.step a))
    (hlo : Integrable fun a => lo a - if a ≤ 0 then χ ⊤ else 0)
    (hhi : Integrable fun a => hi a - if a ≤ 0 then χ ⊤ else 0)
    (le : ∀ a, lo a ≤ χ (x.step a) ∧ χ (x.step a) ≤ hi a) : Integrable (step_character_difference χ x) :=
  integrable_of_le_of_le (lp_element_measurable.sub (Measurable.ite measurableSet_Iic measurable_const
    measurable_const)).aestronglyMeasurable (.of_forall fun a => sub_le_sub_right (le a).1 _)
    (.of_forall fun a => sub_le_sub_right (le a).2 _) hlo hhi

theorem truncation_in_interval_orthogonal_pair_lattice_steps_2 (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : x.is_unit_dilation A ∈ Icc (x ⊓ 0) (x ⊔ 0) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [restrict_step_eq_ite, inf_step_distrib, zero_step_eq_ite]
    split_ifs <;> first | exact le_top | exact inf_le_left | exact inf_le_right | linarith [A.coe_nonneg]
  · rw [restrict_step_eq_ite, sup_step_distrib, zero_step_eq_ite]
    split_ifs <;> first | exact bot_le | exact le_sup_left | exact le_sup_right | linarith [A.coe_nonneg]

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
