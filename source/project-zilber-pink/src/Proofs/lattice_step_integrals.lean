module

public import Proofs.path_integral_convergence
public import Proofs.step_integral_lattice

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice
variable {L : Type*} [valued_complete_lattice L] {χ ψ : L → ℝ} {x y : step_function_structure_entropy_decomposition_determinant L}

def step_character_difference (χ : L → ℝ) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : ℝ := χ (x.step a) - if a ≤ 0 then χ ⊤ else 0

theorem integral_represents (int : Integrable (step_character_difference χ x)) :
    degree_integral_orthogonal_pair_lattice_steps χ x = ∫ a, step_character_difference χ x a :=
  eq_integral int

theorem at_zero_is_zero_orthogonal_pair_lattice_steps_3 (h₀ : χ ⊥ = 0) : degree_integral_orthogonal_pair_lattice_steps χ (0 : step_function_structure_entropy_decomposition_determinant L) = 0 := by
  rw [degree_integral_orthogonal_pair_lattice_steps, setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_,
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_, add_zero]
  · simp [zero_step_in_distinguished_subset, mem_Iic.1 ha]
  · simp [zero_step_in_distinguished_subset, not_le.2 (mem_Ioi.1 ha), h₀]

theorem scalar_multiplication_orthogonal_pair_lattice_steps (c : ℝ) (χ : L → ℝ) (x : step_function_structure_entropy_decomposition_determinant L) :
    degree_integral_orthogonal_pair_lattice_steps (fun S => c * χ S) x = c * degree_integral_orthogonal_pair_lattice_steps χ x := by
  simp only [degree_integral_orthogonal_pair_lattice_steps, ← mul_sub, integral_const_mul, mul_add]

private theorem integral_scaling_invariant_set_orthogonal_pair_lattice_steps_3 {s : Set ℝ} (hs : MeasurableSet s) {t : ℝ} (ht : 0 < t)
    (u_range_countable : ∀ a, a / t ∈ s ↔ a ∈ s) (f : ℝ → ℝ) : ∫ a in s, f (a / t) = t * ∫ a in s, f a := by
  have e : (s.indicator fun a => f (a / t)) = fun a => s.indicator f (a / t) := by
    ext a
    by_cases h : a ∈ s <;> simp [indicator, h, u_range_countable]
  rw [← integral_indicator hs, ← integral_indicator hs, e, Measure.integral_comp_div, abs_of_pos ht,
    smul_eq_mul]

theorem homogeneity_orthogonal_pair_lattice_steps (h₀ : χ ⊥ = 0) (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) :
    degree_integral_orthogonal_pair_lattice_steps χ (t • x) = t * degree_integral_orthogonal_pair_lattice_steps χ x := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [at_zero_is_zero_orthogonal_pair_lattice_steps_3 h₀]
  have ht' : (0 : ℝ) < t := by positivity
  simp only [degree_integral_orthogonal_pair_lattice_steps, smul_step_eq_apply ht]
  rw [integral_scaling_invariant_set_orthogonal_pair_lattice_steps_3 measurableSet_Ioi ht'
      (fun a => by simp [lt_div_iff₀ ht']) (fun a => χ (x.step a)),
    integral_scaling_invariant_set_orthogonal_pair_lattice_steps_3 measurableSet_Iic ht'
      (fun a => by simp [div_le_iff₀ ht']) (fun a => χ (x.step a) - χ ⊤),
    mul_add]

theorem lintegral_step_scaling_orthogonal_pair_lattice_steps_3 {ε : L → ℝ≥0∞} (h₀ : ε ⊥ = 0) (h₁ : ε ⊤ = 0) (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) :
    ∫⁻ a, ε ((t • x).step a) = t * ∫⁻ a, ε (x.step a) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [zero_step_in_distinguished_subset, apply_ite ε, h₀, h₁]
  have ht' : (t : ℝ)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.2 ht)
  have e := lintegral_map_equiv (fun a => ε (x.step a)) (MeasurableEquiv.mulRight₀ _ ht')
    (μ := volume)
  rw [show ⇑(MeasurableEquiv.mulRight₀ _ ht') = (· * (t : ℝ)⁻¹) from rfl,
    Real.map_volume_mul_right ht', lintegral_smul_measure, inv_inv] at e
  simpa [smul_step_eq_apply ht, div_eq_mul_inv] using e.symm

theorem lipschitz_bound_orthogonal_pair_lattice_steps {C : ℝ} (hC : 0 ≤ C) (minimizer_stability : ∀ S T, χ S - χ T ≤ C * D1_lt_d S T)
    (hx : Integrable (step_character_difference χ x)) (hy : Integrable (step_character_difference χ y)) :
    degree_integral_orthogonal_pair_lattice_steps χ x - degree_integral_orthogonal_pair_lattice_steps χ y ≤ C * √(lift_sum_formula L) * dist x y := by
  rw [integral_represents hx, integral_represents hy, ← integral_sub hx hy]
  have hd := integral_step_distance_bound x y
  calc _ ≤ ∫ a, C * D1_lt_d (x.step a) (y.step a) :=
        integral_mono (hx.sub hy) (hd.1.const_mul C) fun a => by
          simp only [step_character_difference, Pi.sub_apply]; linarith [minimizer_stability (x.step a) (y.step a)]
    _ ≤ _ := by rw [integral_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hd.2 hC

theorem _root_.entropy_decomposition_determinant.valued_lattice.chi_lipschitz_bound {C : ℝ}
    (lipschitz_function_exists : ∀ S T, T ≤ S → |χ S - χ T| ≤ C * (val S - val T)) (S T : L) :
    χ S - χ T ≤ C * D1_lt_d S T := by
  have hm : C * _ = C * _ := congrArg (C * ·) (valued_lattice.val_add_modular S T)
  rw [D1_lt_d]
  linarith [lipschitz_function_exists S (S ⊓ T) inf_le_left, lipschitz_function_exists T (S ⊓ T) inf_le_right,
    le_abs_self (χ S - χ (S ⊓ T)), neg_abs_le (χ T - χ (S ⊓ T))]

theorem integrability_of_bounded_step_function {lo hi : ℝ → ℝ} (measurable_coe_x : Measurable fun a => χ (x.step a))
    (hlo : Integrable fun a => lo a - if a ≤ 0 then χ ⊤ else 0)
    (hhi : Integrable fun a => hi a - if a ≤ 0 then χ ⊤ else 0)
    (le : ∀ a, lo a ≤ χ (x.step a) ∧ χ (x.step a) ≤ hi a) : Integrable (step_character_difference χ x) := by
  refine integrable_of_le_of_le (measurable_coe_x.sub (Measurable.ite measurableSet_Iic measurable_const
    measurable_const)).aestronglyMeasurable (.of_forall fun a => ?_) (.of_forall fun a => ?_)
    hlo hhi
  all_goals simp only [step_character_difference]; linarith [le a]

theorem truncation_in_interval_orthogonal_pair_lattice_steps_3 (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : x.is_rat_trunc A ∈ Icc (x ⊓ 0) (x ⊔ 0) := by
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> simp only [inf_step_distrib, sup_step_distrib, zero_step_in_distinguished_subset, restrict_step_eq_ite] <;>
    split_ifs <;> first
      | exact le_top | exact bot_le | exact inf_le_left | exact le_sup_left
      | (exfalso; linarith [A.coe_nonneg]) | simp

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
