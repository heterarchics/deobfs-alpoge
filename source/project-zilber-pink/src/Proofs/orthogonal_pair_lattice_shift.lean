module

public import Proofs.lattice_eval_orthogonal

import Proofs.step_function_integration_2

import Proofs.measure_call_option_identity

@[expose] public section

open Filter Topology MeasureTheory Set

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.adjoin_derivation_lift

open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant

variable {L : Type*} [valued_complete_lattice L] {n n' x y : step_function_structure_entropy_decomposition_determinant L}

theorem inf_eq_min_map (x y : step_function_structure_entropy_decomposition_determinant L) : (x ⊓ y).measure_m_equals_opaque_constant = (joint_step_measure x y).map fun p => min p.1 p.2 := by
  refine marginal_measure_uniqueness _ fun a => ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici,
    show (fun p : ℝ × ℝ => min p.1 p.2) ⁻¹' Ici a = Ici a ×ˢ Ici a by
      ext; simp only [mem_preimage, mem_prod, mem_Ici, le_min_iff], joint_cdf_quadrant_formula]; rfl
theorem integral_max_minus_r_formula (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) :
    ∫ p, max (p.2 - p.1 - r) 0 ∂joint_step_measure x y = y.step_mean - (x.translate_step r ⊓ y).step_mean := by
  have h2 : Integrable (fun p : ℝ × ℝ => p.2) (joint_step_measure x y) :=
    (snd_memLp_two_product_measure x y).integrable one_le_two
  rw [step_function_structure_entropy_decomposition_determinant.step_mean, step_function_structure_entropy_decomposition_determinant.step_mean, inf_eq_min_map, shift_first_coord, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), ← product_measure_snd_eq_second x y,
    integral_map measurable_snd.aemeasurable (by fun_prop),
    ← integral_sub h2 (g := fun p : ℝ × ℝ => min (p.1 + r) p.2)
      ((((fst_memLp_two_product_measure x y).integrable one_le_two).add (integrable_const r)).inf h2)]
  congr 1 with p; rw [min_def, max_def]; split_ifs <;> linarith
theorem inf_shift_add (h : is_orthogonal_pair n n') (hx : good_matrix_predicate n n' x) (hy : good_matrix_predicate n n' y) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)).step_mean = (x ⊓ y).step_mean + n.step_mean := by
  have e1 := avg_monotone (le_inf (sup_convolution_monotone inf_le_left le_rfl) (sup_convolution_monotone inf_le_right le_rfl) :
    (x ⊓ y) ⊞₂ n ≤ (x ⊞₂ n) ⊓ (y ⊞₂ n))
  have e2 := avg_monotone (le_inf
    (by simpa [h.between_add_n_identity hx] using sup_convolution_monotone (inf_le_left : _ ≤ x ⊞₂ n) (le_refl n'))
    (by simpa [h.between_add_n_identity hy] using sup_convolution_monotone (inf_le_right : _ ≤ y ⊞₂ n) (le_refl n')) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)) ⊞₂ n' ≤ x ⊓ y)
  rw [sup_additivity_of_v] at e1 e2; linarith [h.step_mean]
theorem scalar_mul_preserves_submodule_projection_idempotent (hx : good_matrix_predicate n n' x) (r : ℝ) : good_matrix_predicate n n' (x.translate_step r) :=
  fun a => hx (a - r)
theorem pair_diff_invariant_under_shift (h : is_orthogonal_pair n n') (hx : good_matrix_predicate n n' x) (hy : good_matrix_predicate n n' y) :
    ((joint_step_measure (x ⊞₂ n) (y ⊞₂ n)).map fun q => q.1 - q.2) = (joint_step_measure x y).map fun q => q.1 - q.2 := by
  rw [joint_measure_swap (y ⊞₂ n), joint_measure_swap y, Measure.map_map (by fun_prop) measurable_swap,
    Measure.map_map (by fun_prop) measurable_swap]
  simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap]
  have int (u v : step_function_structure_entropy_decomposition_determinant L) : Integrable id ((joint_step_measure u v).map fun q => q.2 - q.1) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).2
      (((snd_memLp_two_product_measure u v).integrable one_le_two).sub ((fst_memLp_two_product_measure u v).integrable one_le_two))
  refine call_option_measure_moments.measure_determined_by_call_prices (int _ _) (int _ _) fun r => ?_
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    integral_max_minus_r_formula, integral_max_minus_r_formula, ← shift_convolution_commute, inf_shift_add h (scalar_mul_preserves_submodule_projection_idempotent hy r) hx,
    sup_additivity_of_v]; ring

end entropy_decomposition_determinant.probabilistic_independence_bounds.adjoin_derivation_lift
