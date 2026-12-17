module

public import Proofs.antitone_measure_product
public import Proofs.tensor_step_lattice_ops
public import Proofs.modular_lattice_metric_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
variable {L : Type*} [valued_complete_lattice L]

def prod_card_bound (x y : step_function_structure_entropy_decomposition_determinant L) : ℝ := ∫ p, p.1 * p.2 ∂joint_step_measure x y

private theorem pair_fst_integrable (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => p.1) (joint_step_measure x y) :=
  (fst_memLp_two_product_measure x y).integrable one_le_two

private theorem product_gamma_integrable (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (joint_step_measure x y) :=
  (fst_memLp_two_product_measure x y).integrable_mul (snd_memLp_two_product_measure x y)

theorem step_function_integral_identity (z x : step_function_structure_entropy_decomposition_determinant L) {U : Set ℝ} (hU : IsUpperSet U) :
    prod_card_bound z (lift_equiv (⨆ b ∈ U, x.step b)) = ∫ p, p.1 * U.indicator 1 p.2 ∂joint_step_measure z x := by
  have h := joint_measure_map_under_composition id (U.indicator 1) identity_satisfies_ultrafilter_limit_structure_3 (upper_set_indicator_is_monotone_map hU) z x
  rw [comp_identity] at h
  rw [sup_over_upper_set_eq_comp_indicator x hU, prod_card_bound, h, integral_map]
  · rfl
  · exact (measurable_fst.prodMk
      ((upper_set_indicator_is_monotone_map hU).mono.measurable.comp measurable_snd)).aemeasurable
  · fun_prop

theorem step_integral_representation_step_convolution_cross_integrals_2 (z x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    prod_card_bound z (lift_equiv (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂joint_step_measure z x := by
  rw [← step_sup_eq_at_lower_bound, step_function_integral_identity z x (isUpperSet_Ici a)]
  simp [indicator_apply]

theorem cross_integral_top (z x : step_function_structure_entropy_decomposition_determinant L) : prod_card_bound z (lift_equiv ⊤) = ∫ p, p.1 ∂joint_step_measure z x := by
  simpa [x.top] using step_function_integral_identity z x isUpperSet_univ

theorem functional_step_decomposition (z x : step_function_structure_entropy_decomposition_determinant L) : prod_card_bound z x = degree_integral_orthogonal_pair_lattice_steps (fun S => prod_card_bound z (lift_equiv S)) x := by
  simp only [degree_integral_orthogonal_pair_lattice_steps, step_integral_representation_step_convolution_cross_integrals_2]
  rw [cross_integral_top z x, split_integral_with_threshold (inner_product_step_integrable measurable_snd measurable_fst
      (pair_fst_integrable z x) (product_gamma_integrable z x)),
    integral_step_function_equals_integral_gf measurable_snd measurable_fst (pair_fst_integrable z x) (product_gamma_integrable z x)]
  rfl

theorem step_functional_integrability (z : step_function_structure_entropy_decomposition_determinant L) (S : L) :
    Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      prod_card_bound z (lift_equiv S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet ((univ : Set ℝ) ×ˢ Ici (1 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ici
  set g : ℝ × ℝ → ℝ := (univ ×ˢ Ici 1).indicator 1
  have gl_int_to_matrix_R : Measurable g := measurable_one.indicator hs
  have gi : Integrable g (joint_step_measure z (lift_equiv S)) := (integrable_const 1).indicator hs
  have h_integrable_8 : Integrable (fun p => g p * p.1) (joint_step_measure z (lift_equiv S)) :=
    ((pair_fst_integrable z (lift_equiv S)).indicator hs).congr
      (ae_of_all _ fun p => by simp [g, indicator_apply])
  have hS : (lift_equiv S).step 1 = S := step_eq_self_when_a_in_zero_one S one_pos le_rfl
  have key (a : ℝ) : ((∫ p, g p * (if a ≤ p.1 then 1 else 0) ∂joint_step_measure z (lift_equiv S)) -
      if a ≤ 0 then ∫ p, g p ∂joint_step_measure z (lift_equiv S) else 0) =
      val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
    have e1 : (fun p => g p * if a ≤ p.1 then 1 else 0) = (Ici a ×ˢ Ici (1 : ℝ)).indicator 1 := by
      ext p
      simp only [g, indicator_apply, mem_prod, mem_univ, mem_Ici, Pi.one_apply]
      split_ifs <;> simp_all
    rw [e1, integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici),
      integral_indicator_one hs, joint_cdf_quadrant_formula, joint_measure_marginal_snd, hS]
  refine ⟨(inner_product_step_integrable measurable_fst gl_int_to_matrix_R gi h_integrable_8).congr (ae_of_all _ key), ?_⟩
  have h := step_integral_representation_step_convolution_cross_integrals_2 z (lift_equiv S) 1
  rw [hS] at h
  rw [h, ← integral_congr_ae (ae_of_all _ key), integral_step_function_equals_integral_gf measurable_fst gl_int_to_matrix_R gi h_integrable_8]
  simp [g, indicator_apply, mul_comm]

theorem cross_integral_bot_zero (z : step_function_structure_entropy_decomposition_determinant L) : prod_card_bound z (lift_equiv ⊥) = 0 := by
  simp [(step_functional_integrability z ⊥).2, valued_complete_lattice.val_bot]

theorem step_functional_submodular (z : step_function_structure_entropy_decomposition_determinant L) (S T : L) :
    prod_card_bound z (lift_equiv S) + prod_card_bound z (lift_equiv T) ≤ prod_card_bound z (lift_equiv (S ⊔ T)) + prod_card_bound z (lift_equiv (S ⊓ T)) := by
  obtain ⟨i_two_ge_one, h1⟩ := step_functional_integrability z S
  obtain ⟨inv_gamma_mul_eq_one, h2⟩ := step_functional_integrability z T
  obtain ⟨iterate_three_eq_compose, h3⟩ := step_functional_integrability z (S ⊔ T)
  obtain ⟨iterate_four_eq_compose, h4⟩ := step_functional_integrability z (S ⊓ T)
  rw [h1, h2, h3, h4, ← integral_add i_two_ge_one inv_gamma_mul_eq_one, ← integral_add iterate_three_eq_compose iterate_four_eq_compose]
  refine integral_mono (i_two_ge_one.add inv_gamma_mul_eq_one) (iterate_three_eq_compose.add iterate_four_eq_compose) fun a => ?_
  have matrix_right_inverse := valued_lattice.meet_sum_inequality (z.step a) S T
  have matrix_left_inverse := valued_lattice.val_add_modular S T
  dsimp only
  split_ifs <;> linarith

theorem step_functional_superadditive (z : step_function_structure_entropy_decomposition_determinant L) {x y : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) :
    prod_card_bound z x + prod_card_bound z y ≤ prod_card_bound z (height_sum_le_bounded_arithmetic_instances_3 x y) := by
  rw [functional_step_decomposition z x, functional_step_decomposition z y, functional_step_decomposition z (height_sum_le_bounded_arithmetic_instances_3 x y)]
  exact deg_sublattice_subadditivity _ ⊤ (cross_integral_bot_zero z) (fun a _ b _ => step_functional_submodular z a b) hx hy
    (fun _ => Sublattice.mem_top _) (fun _ => Sublattice.mem_top _)

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
