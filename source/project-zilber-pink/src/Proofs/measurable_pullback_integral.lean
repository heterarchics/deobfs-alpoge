module

public import Proofs.kl_divergence_spectral_bound
public import Proofs.bounded_measurable_functions

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
open normed_smul_metric_space katet_metric_space full_equivalence_data lp2_nonneg_cone_analysis
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}

def mod_p_real (p : ℕ) (x : ℝ) : ℝ := if x < p then x else x / p
omit [Fact p.Prime] in
theorem map_is_measurable : Measurable (mod_p_real p) := by
  unfold mod_p_real
  exact Measurable.ite measurableSet_Iio measurable_id (measurable_id.div_const _)

omit [Fact p.Prime] in
theorem map_range_in_interval {lo x : ℝ} (h₁ : 1 < lo) (h₂ : lo < p) (hx : x ∈ Icc lo (p * lo)) :
    mod_p_real p x ∈ Ico (1 : ℝ) p := by
  have hp : (0 : ℝ) < p := by linarith
  unfold mod_p_real
  split_ifs with h
  · exact ⟨by linarith [hx.1], h⟩
  · exact ⟨(one_le_div hp).2 (not_lt.1 h), (div_lt_iff₀ hp).2 (by nlinarith [hx.2])⟩

def pull (γ : bounded_measurable_function (p := p)) (x : ℝ) : ℝ := γ.1 (mod_p_real p x) * x⁻¹

namespace Spec
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : full_equivalence_data a} {lo : ℝ} (S : Spec X lo)
def m : Measure ℝ := (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal).map (mod_p_real p)
theorem pull_integral_change_of_variables (γ γ' : bounded_measurable_function (p := p)) :
    ∫ x, pull γ x * pull γ' x ∂S.n = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂S.m := by
  have hγ : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) :=
    γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [Spec.m, integral_map map_is_measurable.aemeasurable hγ.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul
      (show Measurable fun x : ℝ => (x⁻¹ * x⁻¹).toNNReal by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [pull, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_self_nonneg x⁻¹)]
  ring

theorem indicator_function_property [IsAlgClosed K] (hM : M.lift_sum_formula = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (S.J.I (A.indicator fun _ => 1)).is_extremal_condition := by
  have h1 : good_sequence_properties S.n fun _ => (1 : ℝ) := .const zero_le_one
  refine is_extremal_condition.index_var hM (S.J.integral_additivity_integral_properties (h1.pred_dom_indicator hA) (h1.pred_dom_indicator hA.compl) h1
    (ae_of_all _ fun x => ?_)) ?_ S.lift_to_non_T_sigma
  · by_cases hx : x ∈ A <;> simp [hx]
  · rw [S.J.fin_sum_inclusion (h1.pred_dom_indicator hA) (h1.pred_dom_indicator hA.compl)]
    exact integral_eq_zero_of_ae (ae_of_all _ fun x => by by_cases hx : x ∈ A <;> simp [hx])

variable (h₁ : 1 < lo) (h₂ : lo < p)
include h₁ h₂
theorem pull_is_integrable (γ : bounded_measurable_function (p := p)) : good_sequence_properties S.n (pull γ) := by
  obtain ⟨B, hB⟩ := γ.2.2
  refine .bounded_lp2_nonneg_algebraic_closure ((γ.2.1.comp map_is_measurable).coe_nnreal_real.mul measurable_inv) B
    (S.supp.mono fun x hx => ?_)
  have hx1 : 1 ≤ x := h₁.le.trans hx.1
  have hγ : γ.1 (mod_p_real p x) ≤ B := hB ⟨_, map_range_in_interval h₁ h₂ hx, rfl⟩
  exact ⟨mul_nonneg (NNReal.coe_nonneg _) (inv_nonneg.2 (by linarith)),
    (mul_le_of_le_one_right (NNReal.coe_nonneg _) (inv_le_one_of_one_le₀ hx1)).trans hγ⟩

theorem pull_indicator_satisfies_property [IsAlgClosed K] (hM : M.lift_sum_formula = 1) (I : Set ℝ) (γ : bounded_measurable_function (p := p))
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) : (S.J.I (pull γ)).is_extremal_condition := by
  set G := mod_p_real p ⁻¹' {μ | γ.1 μ ≠ 0}
  have hG : MeasurableSet G := map_is_measurable (γ.2.1 (measurableSet_singleton 0)).compl
  have h1 : good_sequence_properties S.n fun _ => (1 : ℝ) := .const zero_le_one
  set c : ℝ≥0 := (p : ℝ≥0) ^ (-1 : ℤ)
  have hP : MeasurableSet (Iio (p : ℝ)) := measurableSet_Iio
  have hA := h1.pred_dom_indicator (hG.inter hP)
  have hB := h1.pred_dom_indicator (hG.diff hP)
  have hB' := hB.smul c
  have hX := S.indicator_function_property hM (hG.inter hP)
  refine is_extremal_condition.height_sum_le_bounded_arithmetic_instances_3 hM (S.J.integral_additivity_integral_properties hA hB' (S.pull_is_integrable h₁ h₂ γ) ?_) ?_ hX
    (is_extremal_condition.congr hM ((S.indicator_function_property hM (hG.diff hP)).scalar_mul_nnreal_preserves_property hM (-1))
      (equiv_symm_inner_product_convergence (S.J.equivariant_smul_preserves_equivariance c hB hB' (ae_of_all _ fun _ => rfl))))
  · filter_upwards [S.supp] with x hx
    have hw := map_range_in_interval h₁ h₂ hx
    have hw0 : 0 < mod_p_real p x := by linarith [hw.1]
    have e : mod_p_real p x = if x < p then x else x / p := rfl
    have hx0 : x ≠ 0 := by linarith [hx.1]
    by_cases hI : mod_p_real p x ∈ I <;> by_cases hxp : x < p <;>
      simp [G, pull, c, h, hI, hxp, hw0, max_eq_left hw0.le] <;> simp [e, hxp] <;>
      field_simp
  · rw [S.J.fin_sum_inclusion hA hB']
    exact integral_eq_zero_of_ae (ae_of_all _ fun x => by
      by_cases hx : x ∈ G ∩ Iio (p : ℝ) <;> simp_all)

include S in
theorem dense_module_construction [IsAlgClosed K] (hM : M.lift_sum_formula = 1) : Nonempty (hilbert_space_like_structure X) := by
  have hlo : 0 < lo := by linarith
  have hi := S.inverse_is_measurable hlo
  have : IsFiniteMeasure (S.n.withDensity fun x => ((x⁻¹ * x⁻¹).toNNReal : ENNReal)) :=
    isFiniteMeasure_withDensity_ofReal (hi.product_gamma_integrable hi).2
  have hadm := S.pull_is_integrable h₁ h₂
  exact ⟨{
    m := S.m
    fin := by unfold Spec.m; infer_instance
    supp := by
      rw [Spec.m, Measure.map_apply map_is_measurable measurableSet_Ico.compl]
      exact withDensity_absolutelyContinuous _ _
        (ae_iff.1 (S.supp.mono fun x hx => map_range_in_interval h₁ h₂ hx))
    is_orthogonal_to_span_generalized := fun γ => S.J.I (pull γ)
    add := fun γ γ' h_bounded_meas h => S.J.integral_additivity_integral_properties (hadm γ) (hadm γ') (hadm h_bounded_meas)
      (ae_of_all _ fun x => by simp [pull, h, add_mul])
    smul := fun c γ γ' h => S.J.equivariant_smul_preserves_equivariance c (hadm γ) (hadm γ')
      (ae_of_all _ fun x => by simp [pull, h, mul_assoc])
    invariant_2 := fun γ γ' => (S.J.fin_sum_inclusion (hadm γ) (hadm γ')).trans (S.pull_integral_change_of_variables γ γ')
    one := equiv_trans_inner_product_convergence (S.J.box_eqv (S.inverse_is_measurable hlo) (hadm _)
      (ae_of_all _ fun x => by simp [pull, bounded_measurable_function.const])) (S.equiv_relation_inverse_to_X hlo)
    indicator_is_extremal := fun I γ h => S.pull_indicator_satisfies_property h₁ h₂ hM I γ h }⟩

end Spec

end entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
