module

public import Proofs.spectral_measure_integral_bounds
public import Proofs.bounded_measurable_valuations

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
open normed_smul_metric_space katet_metric_space full_equivalence_data lp2_nonneg_cone_analysis
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}

def mod_p_real (p : ℕ) (x : ℝ) : ℝ := if x < p then x else x / p
omit [Fact p.Prime] in
theorem mod_p_real_measurable : Measurable (mod_p_real p) :=
  Measurable.ite measurableSet_Iio measurable_id (measurable_id.div_const _)
omit [Fact p.Prime] in
theorem mod_p_real_range {lo x : ℝ} (h₁ : 1 < lo) (h₂ : lo < p) (hx : x ∈ Icc lo (p * lo)) : mod_p_real p x ∈ Ico (1 : ℝ) p := by
  have hp : (0 : ℝ) < p := by linarith
  unfold mod_p_real
  split_ifs with h
  · exact ⟨by linarith [hx.1], h⟩
  · exact ⟨(one_le_div hp).2 (not_lt.1 h), ((div_le_iff₀' hp).2 hx.2).trans_lt h₂⟩
def pull (γ : bounded_measurable_function (p := p)) (x : ℝ) : ℝ := γ.1 (mod_p_real p x) * x⁻¹

namespace Spec
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : full_equivalence_data a} {lo : ℝ} (S : Spec X lo)
def m : Measure ℝ := (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal).map (mod_p_real p)
theorem pull_inner_product_identity (γ γ' : bounded_measurable_function (p := p)) :
    ∫ x, pull γ x * pull γ' x ∂S.n = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂S.m := by
  have hm : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [m, integral_map mod_p_real_measurable.aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (by fun_prop)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [pull, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_self_nonneg x⁻¹)]
  ring
theorem indicator_function_is_extremal_integral [IsAlgClosed K] (hM : M.top_val = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (S.J.I (A.indicator fun _ => 1)).is_extremal_condition := by
  have a₁ : good_sequence_properties S.n fun _ => 1 := .const zero_le_one
  refine is_extremal_condition.color_indicator hM (S.J.integral_additive (a₁.admissible_indicator hA) (a₁.admissible_indicator hA.compl) a₁
    (.of_forall fun x => (indicator_self_add_compl_apply A (fun _ => 1) x).symm)) ?_ S.lift_to_non_T_sigma
  rw [S.J.inner_product_form (a₁.admissible_indicator hA) (a₁.admissible_indicator hA.compl)]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

variable (h₁ : 1 < lo) (h₂ : lo < p)
include h₁ h₂
theorem pull_is_integrable_with_respect_to_measure (γ : bounded_measurable_function (p := p)) : good_sequence_properties S.n (pull γ) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine .bounded_measurable_implies_lp2_nonneg ((γ.2.1.comp mod_p_real_measurable).coe_nnreal_real.mul measurable_inv) C (S.supp.mono fun x hx => ?_)
  have hx1 : 1 ≤ x := h₁.le.trans hx.1
  have hx0 : 0 ≤ x⁻¹ := inv_nonneg.2 (zero_le_one.trans hx1)
  have hγ : (γ.1 (mod_p_real p x) : ℝ) ≤ C := hC ⟨_, mod_p_real_range h₁ h₂ hx, rfl⟩
  exact ⟨mul_nonneg (γ.1 _).2 hx0, (mul_le_of_le_one_right (γ.1 _).2 (inv_le_one_of_one_le₀ hx1)).trans hγ⟩

theorem pull_indicator_satisfies_extremal_condition [IsAlgClosed K] (hM : M.top_val = 1) (I : Set ℝ) (γ : bounded_measurable_function (p := p))
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) : (S.J.I (pull γ)).is_extremal_condition := by
  have hp : (0 : ℝ) < p := by linarith
  have a₁ : good_sequence_properties S.n fun _ => 1 := .const zero_le_one
  let T := {x | γ.1 (mod_p_real p x) ≠ 0}
  have hT : MeasurableSet T := (γ.2.1.comp mod_p_real_measurable) (measurableSet_singleton 0).compl
  have hA : MeasurableSet (T ∩ Iio (p : ℝ)) := hT.inter measurableSet_Iio
  have hB : MeasurableSet (T ∩ Ici (p : ℝ)) := hT.inter measurableSet_Ici
  have mem_bot_filter := (a₁.admissible_indicator hB).smul ((p : ℝ≥0) ^ (-1 : ℤ))
  refine is_extremal_condition.derivation_finite_sum_bound hM (S.J.integral_additive (a₁.admissible_indicator hA) mem_bot_filter (S.pull_is_integrable_with_respect_to_measure h₁ h₂ γ) ?_) ?_ (S.indicator_function_is_extremal_integral hM hA)
    (((S.indicator_function_is_extremal_integral hM hB).integer_power_smul_preserves hM (-1)).congr hM
      (equiv_symm_inner_product_convergence (S.J.equivalence_preserved_under_scaling _ (a₁.admissible_indicator hB) mem_bot_filter (.of_forall fun _ => rfl))))
  · filter_upwards [S.supp] with x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    by_cases h_prod_ne_zero_2 : x ∈ T
    · have hw : (γ.1 (mod_p_real p x) : ℝ) = mod_p_real p x := by
        have hI : mod_p_real p x ∈ I := mem_of_indicator_ne_zero (h _ ▸ show γ.1 (mod_p_real p x) ≠ 0 from h_prod_ne_zero_2)
        rw [h, indicator_of_mem hI, Real.coe_toNNReal _ (zero_le_one.trans (mod_p_real_range h₁ h₂ hx).1)]
      rw [pull, hw, mod_p_real]
      by_cases hxp : x < p
      · simp [h_prod_ne_zero_2, hxp, hx0]
      · simp only [hxp, ite_false, mem_inter_iff, h_prod_ne_zero_2, mem_Iio, and_false, not_false_eq_true, indicator_of_notMem,
          mem_Ici, not_lt.1 hxp, and_self, indicator_of_mem, zpow_neg, zpow_one, NNReal.coe_inv, NNReal.coe_natCast]
        field_simp
        ring
    · have h0 : γ.1 (mod_p_real p x) = 0 := not_not.1 h_prod_ne_zero_2
      simp [pull, h_prod_ne_zero_2, h0]
  · rw [S.J.inner_product_form (a₁.admissible_indicator hA) mem_bot_filter]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    by_cases hx : x < p <;> simp [hx]

include S in
theorem filtration_yields_object [IsAlgClosed K] (hM : M.top_val = 1) : Nonempty (measure_supported_on_interval_with_add_smul_inner_product_axioms X) := by
  have hlo : 0 < lo := zero_lt_one.trans h₁
  have hz := S.inverse_is_integrable hlo
  have hγ := S.pull_is_integrable_with_respect_to_measure h₁ h₂
  have hfin : IsFiniteMeasure (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal) :=
    isFiniteMeasure_withDensity_ofReal (hz.linear_gaussian_integrable hz).hasFiniteIntegral
  refine ⟨{ m := S.m
            fin := by unfold m; infer_instance
            supp := ?_
            invariant_extends_to_all_levels := fun γ => S.J.I (pull γ)
            add := fun γ γ' h_bounded_meas h => S.J.integral_additive (hγ _) (hγ _) (hγ _) (.of_forall fun x => by simp [pull, h, add_mul])
            smul := fun c γ γ' h => S.J.equivalence_preserved_under_scaling c (hγ _) (hγ _) (.of_forall fun x => by simp [pull, h, mul_assoc])
            up_n_eq_low_iff := fun γ γ' => (S.J.inner_product_form (hγ _) (hγ _)).trans (S.pull_inner_product_identity γ γ')
            one := equiv_trans_inner_product_convergence (S.J.box_eqv hz (hγ _) (.of_forall fun x => by simp [pull, bounded_measurable_function.const])) (S.inverse_equiv_X hlo)
            indicator_is_extremal := S.pull_indicator_satisfies_extremal_condition h₁ h₂ hM }⟩
  rw [m, Measure.map_apply mod_p_real_measurable measurableSet_Ico.compl]
  exact withDensity_absolutelyContinuous _ _ (S.supp.mono fun x hx => mod_p_real_range h₁ h₂ hx)
end Spec

end entropy_decomposition_determinant.probabilistic_independence_bounds.inner_product_convergence
