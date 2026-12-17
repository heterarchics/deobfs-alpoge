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

def weighted_cross_integral (x y : step_function_structure_entropy_decomposition_determinant L) : ℝ := ∫ p, p.1 * p.2 ∂joint_step_measure x y

private theorem pair_fst_integrable (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => p.1) (joint_step_measure x y) :=
  (fst_memLp_two_product_measure x y).integrable one_le_two

private theorem mul_integrable (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (joint_step_measure x y) :=
  (fst_memLp_two_product_measure x y).integrable_mul (snd_memLp_two_product_measure x y)

theorem step_function_integral_identity (z x : step_function_structure_entropy_decomposition_determinant L) {U : Set ℝ} (hU : IsUpperSet U) :
    weighted_cross_integral z (of_submodule (⨆ b ∈ U, x.step b)) = ∫ p, p.1 * U.indicator 1 p.2 ∂joint_step_measure z x := by
  have h := joint_measure_map_under_composition id (U.indicator 1) identity_satisfies_ultrafilter_limit_structure_3 (upper_set_indicator_is_monotone_map hU) z x
  rw [comp_identity] at h
  rw [sup_over_upper_set_eq_comp_indicator x hU, weighted_cross_integral, h, integral_map]
  · rfl
  · exact (measurable_fst.prodMk
      ((upper_set_indicator_is_monotone_map hU).mono.measurable.comp measurable_snd)).aemeasurable
  · fun_prop

theorem step_integral_representation_step_convolution_cross_integrals_2 (z x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    weighted_cross_integral z (of_submodule (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂joint_step_measure z x := by
  rw [← step_sup_eq_at_lower_bound, step_function_integral_identity z x (isUpperSet_Ici a)]
  simp [indicator_apply]

theorem cross_integral_top (z x : step_function_structure_entropy_decomposition_determinant L) : weighted_cross_integral z (of_submodule ⊤) = ∫ p, p.1 ∂joint_step_measure z x := by
  simpa [x.top] using step_function_integral_identity z x isUpperSet_univ

theorem functional_step_decomposition (z x : step_function_structure_entropy_decomposition_determinant L) : weighted_cross_integral z x = degree_integral_orthogonal_pair_lattice_steps (fun S => weighted_cross_integral z (of_submodule S)) x := by
  simp only [degree_integral_orthogonal_pair_lattice_steps, step_integral_representation_step_convolution_cross_integrals_2]
  rw [cross_integral_top z x, split_integral_with_threshold (inner_product_step_integrable measurable_snd measurable_fst
      (pair_fst_integrable z x) (mul_integrable z x)),
    integral_step_function_equals_integral_gf measurable_snd measurable_fst (pair_fst_integrable z x) (mul_integrable z x)]
  rfl

theorem step_functional_integrability (z : step_function_structure_entropy_decomposition_determinant L) (S : L) :
    Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      weighted_cross_integral z (of_submodule S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet ((univ : Set ℝ) ×ˢ Ici (1 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ici
  set g : ℝ × ℝ → ℝ := (univ ×ˢ Ici 1).indicator 1
  have gl_int_to_matrix_R : Measurable g := measurable_one.indicator hs
  have gi : Integrable g (joint_step_measure z (of_submodule S)) := (integrable_const 1).indicator hs
  have h_integrable_13 : Integrable (fun p => g p * p.1) (joint_step_measure z (of_submodule S)) :=
    ((pair_fst_integrable z (of_submodule S)).indicator hs).congr
      (ae_of_all _ fun p => by simp [g, indicator_apply])
  have hS : (of_submodule S).step 1 = S := step_eq_self_when_a_in_zero_one S one_pos le_rfl
  have key (a : ℝ) : ((∫ p, g p * (if a ≤ p.1 then 1 else 0) ∂joint_step_measure z (of_submodule S)) -
      if a ≤ 0 then ∫ p, g p ∂joint_step_measure z (of_submodule S) else 0) =
      val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
    have e1 : (fun p => g p * if a ≤ p.1 then 1 else 0) = (Ici a ×ˢ Ici (1 : ℝ)).indicator 1 := by
      ext p
      simp only [g, indicator_apply, mem_prod, mem_univ, mem_Ici, Pi.one_apply]
      split_ifs <;> simp_all
    rw [e1, integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici),
      integral_indicator_one hs, joint_cdf_quadrant_formula, joint_measure_marginal_snd, hS]
  refine ⟨(inner_product_step_integrable measurable_fst gl_int_to_matrix_R gi h_integrable_13).congr (ae_of_all _ key), ?_⟩
  have h := step_integral_representation_step_convolution_cross_integrals_2 z (of_submodule S) 1
  rw [hS] at h
  rw [h, ← integral_congr_ae (ae_of_all _ key), integral_step_function_equals_integral_gf measurable_fst gl_int_to_matrix_R gi h_integrable_13]
  simp [g, indicator_apply, mul_comm]

theorem cross_integral_bot_zero (z : step_function_structure_entropy_decomposition_determinant L) : weighted_cross_integral z (of_submodule ⊥) = 0 := by
  simp [(step_functional_integrability z ⊥).2, valued_complete_lattice.val_bot]

theorem step_functional_submodular (z : step_function_structure_entropy_decomposition_determinant L) (S T : L) :
    weighted_cross_integral z (of_submodule S) + weighted_cross_integral z (of_submodule T) ≤ weighted_cross_integral z (of_submodule (S ⊔ T)) + weighted_cross_integral z (of_submodule (S ⊓ T)) := by
  obtain ⟨i_two_ge_one, h1⟩ := step_functional_integrability z S
  obtain ⟨alpha_plus_three_le_two_pow_i_two, h2⟩ := step_functional_integrability z T
  obtain ⟨index_type_d_lower_bound_one, h3⟩ := step_functional_integrability z (S ⊔ T)
  obtain ⟨k_times_index_type_d_bounded_by, h4⟩ := step_functional_integrability z (S ⊓ T)
  rw [h1, h2, h3, h4, ← integral_add i_two_ge_one alpha_plus_three_le_two_pow_i_two, ← integral_add index_type_d_lower_bound_one k_times_index_type_d_bounded_by]
  refine integral_mono (i_two_ge_one.add alpha_plus_three_le_two_pow_i_two) (index_type_d_lower_bound_one.add k_times_index_type_d_bounded_by) fun a => ?_
  have ceiling_quotient_formula := valued_lattice.meet_sum_inequality (z.step a) S T
  have degree_formula_local_embedding_approximation := valued_lattice.val_add_modular S T
  dsimp only
  split_ifs <;> linarith

theorem step_functional_superadditive (z : step_function_structure_entropy_decomposition_determinant L) {x y : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) :
    weighted_cross_integral z x + weighted_cross_integral z y ≤ weighted_cross_integral z (marginalize x y) := by
  rw [functional_step_decomposition z x, functional_step_decomposition z y, functional_step_decomposition z (marginalize x y)]
  exact deg_sublattice_subadditivity _ ⊤ (cross_integral_bot_zero z) (fun a _ b _ => step_functional_submodular z a b) hx hy
    (fun _ => Sublattice.mem_top _) (fun _ => Sublattice.mem_top _)

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
