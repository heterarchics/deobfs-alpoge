module
public import Proofs.martingale_eval_projection
public import Proofs.empty_module_16
import Proofs.twisted_map_coefficients

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace martingale_type_via_monotone_linear_growth
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : martingale_type_via_monotone_linear_growth Λ M}
theorem norm_subadditive_martingale_evaluation_projection_properties (ξ η : martingale_type_via_monotone_linear_growth Λ M) : residual_half_max (ξ ⊞₂ η) ≤ ξ.residual_half_max + η.residual_half_max := by
  rcases eq_or_ne ξ.residual_half_max ⊤ with h | h; · simp [h]
  rcases eq_or_ne η.residual_half_max ⊤ with h' | h'; · simp [h']
  obtain ⟨hf, hle⟩ := height_function_weighted_sum_integrability.superadditive ∅ (fun _ => (0 : M.F)) h h'
  rw [← ENNReal.toReal_le_toReal hf (ENNReal.add_ne_top.2 ⟨h, h'⟩), ENNReal.toReal_add h h']
  simp only [divisibility_relation, sup_value, Finset.sum_empty] at hle; linarith
theorem martingale_integrable.box (h : ξ.martingale_integrable) (h' : η.martingale_integrable) : martingale_integrable (ξ ⊞₂ η) :=
  (height_function_weighted_sum_integrability.superadditive ∅ (fun _ => (0 : M.F)) h h').1
theorem martingale_integrable.smul (h : ξ.martingale_integrable) (a : ℝ≥0) : martingale_integrable (a • ξ) := by
  unfold martingale_integrable at *; rw [norm_scalar_mul_martingale_evaluation_projection_properties]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top h
theorem superadditive (h : ξ.martingale_integrable) (h' : η.martingale_integrable) : divisibility_relation N z ξ + divisibility_relation N z η ≤ divisibility_relation N z (ξ ⊞₂ η) :=
  (height_function_weighted_sum_integrability.superadditive N z h h').2
theorem energy_smul (a : ℝ≥0) (ξ : martingale_type_via_monotone_linear_growth Λ M) : divisibility_relation N z (a • ξ) = a * divisibility_relation N z ξ := by
  simp only [divisibility_relation, sup_value, eval_smul_martingale_evaluation_projection_properties, norm_scalar_mul_martingale_evaluation_projection_properties, ← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_sub]
theorem energy_of_embedded (y : M.F) : divisibility_relation N z (c_of_sub_eval Λ y) = ∑ v ∈ N, inner_product_form (z v) y := by
  simp [divisibility_relation, sup_value, eval_eq_integral_on_sub, principal_norm_zero]
theorem quadratic_form_monotone_map_bound {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M M') (h : ξ.martingale_integrable) :
    (ξ.map_gen_x d).martingale_integrable ∧ divisibility_relation N z ξ ≤ divisibility_relation N (fun v => d.to_module_map (z v)) (ξ.map_gen_x d) := height_function_weighted_sum_integrability.quadratic_form_monotone_map_bound N z d h
structure quadratic_form_optimality_structure (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (h : martingale_type_via_monotone_linear_growth Λ M) : Prop where
  fin : h.martingale_integrable
  le : ∀ ξ : martingale_type_via_monotone_linear_growth Λ M, ξ.martingale_integrable → divisibility_relation N z ξ ≤ inner_product_form ξ h
  eq : divisibility_relation N z h = norm_from_origin h ^ 2
variable {N z} {h h' : martingale_type_via_monotone_linear_growth Λ M}
theorem quadratic_form_optimality_structure.energy_minimizer_inequality (H : quadratic_form_optimality_structure N z h) (hξ : ξ.martingale_integrable) : 2 * divisibility_relation N z ξ - norm_from_origin ξ ^ 2 ≤ norm_from_origin h ^ 2 - dist ξ h ^ 2 := by
  linarith [H.le ξ hξ, normed_smul_metric_space.dist_sq_expansion_normed_cone_structure ξ h]
theorem quadratic_form_optimality_structure.antitone_eq_of_le (H : quadratic_form_optimality_structure N z h) (hξ : ξ.martingale_integrable) (h₁ : norm_from_origin h ^ 2 ≤ 2 * divisibility_relation N z ξ - norm_from_origin ξ ^ 2) : ξ = h :=
  dist_le_zero.1 (by nlinarith [H.energy_minimizer_inequality hξ, dist_nonneg (x := ξ) (y := h)])
theorem quadratic_form_optimality_structure.energy_minimizer_bound (H : quadratic_form_optimality_structure N z h) {x : type_c Λ M} (hx : x.sup_value ≠ ∞) :
    ∑ v ∈ N, type_c.lipschitz_extension v (z v) x - x.sup_value.toReal ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule x) h := by
  have := H.le _ (height_function_weighted_sum_integrability.of_finite_mass hx).property_2
  rwa [height_function_weighted_sum_integrability.height_of_finite_val_eq_linear N z hx] at this
private theorem energy_difference_lipschitz (N : Finset (OnePoint K)) (z z' : OnePoint K → M.F) (ξ η : martingale_type_via_monotone_linear_growth Λ M) :
    (divisibility_relation N z ξ - divisibility_relation N z' ξ) - (divisibility_relation N z η - divisibility_relation N z' η) ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist ξ η := by
  have := Finset.sum_le_sum fun v (_ : v ∈ N) => sup_norm_lipschitz_pair ξ η v (z v) (z' v)
  simp only [divisibility_relation, Finset.sum_mul, Finset.sum_sub_distrib] at this ⊢; linarith
theorem quadratic_form_optimality_structure.limit_is_lipschitz {z' : OnePoint K → M.F} (H : quadratic_form_optimality_structure N z h) (H' : quadratic_form_optimality_structure N z' h') :
    dist h h' ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have s1 := H.energy_minimizer_inequality H'.fin; rw [dist_comm h' h] at s1
  have : dist h h' ^ 2 ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist h h' := by
    linarith [H'.energy_minimizer_inequality H.fin, energy_difference_lipschitz N z z' h h', H.eq, H'.eq]
  nlinarith [dist_nonneg (x := h) (y := h'),
    Finset.sum_nonneg fun v (_ : v ∈ N) => dist_nonneg (x := z v) (y := z' v)]
theorem quadratic_form_optimality_structure.S_squared_difference_bound {z' : OnePoint K → M.F} (H : quadratic_form_optimality_structure N z h) (H' : quadratic_form_optimality_structure N z' h') :
    0 ≤ norm_from_origin h' ^ 2 - norm_from_origin h ^ 2 - 2 * (divisibility_relation N z' h - divisibility_relation N z h) ∧
      norm_from_origin h' ^ 2 - norm_from_origin h ^ 2 - 2 * (divisibility_relation N z' h - divisibility_relation N z h) ≤ 2 * (∑ v ∈ N, dist (z v) (z' v)) ^ 2 := by
  have s1 := H.energy_minimizer_inequality H'.fin; rw [dist_comm h' h] at s1
  have s2 := H'.energy_minimizer_inequality H.fin
  constructor
  · nlinarith [H.eq, sq_nonneg (dist h h')]
  · nlinarith [H.eq, H'.eq, energy_difference_lipschitz N z z' h h', sq_nonneg ((∑ v ∈ N, dist (z v) (z' v)) - dist h h'),
      sq_nonneg (∑ v ∈ N, dist (z v) (z' v))]
end martingale_type_via_monotone_linear_growth
theorem matrix_step_function_data_structure.neg_at_zero {k : ℕ} (D : matrix_step_function_data_structure M k) (Λ : chain_threshold_structure K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.integral_step_def v (def_height_bounds_and_constructions_3 (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure N z (D.mk_step_function_data.martingale_from_chain Λ 0) := by
  have hE : height_function_weighted_sum_integrability.finset_enumerated_by N nd := ⟨height_function_weighted_sum_integrability.nd_injective D hg, hN⟩
  have le := fun (ξ : martingale_type_via_monotone_linear_growth Λ M) (hξ : ξ.martingale_integrable) => height_function_weighted_sum_integrability.norm_bound_by_comparison D Λ hg hE hz hξ
  have fin := (D.mk_step_function_data.constructed_map_properties (Λ := Λ) 0).1
  exact ⟨fin, le, le_antisymm ((le _ fin).trans_eq (normed_smul_metric_space.norm_sq_eq_sq_norm _)) (height_function_weighted_sum_integrability.squared_norm_lower_bound D Λ hg hE hz)⟩
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
