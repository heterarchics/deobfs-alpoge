module

public import Proofs.evaluation_projection_bounds
public import Proofs.empty_module_14
import Proofs.frobenius_twist_height_bound

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace transcendental_extension_transcendental_valuation_approximation_2
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : transcendental_extension_transcendental_valuation_approximation_2 Λ M}
theorem norm_subadditivity_martingale_evaluation_projection_properties (ξ η : transcendental_extension_transcendental_valuation_approximation_2 Λ M) : martingale_total_integral (ξ ⊞₂ η) ≤ ξ.martingale_total_integral + η.martingale_total_integral := by
  by_cases h : ξ.martingale_total_integral + η.martingale_total_integral = ∞
  · exact h ▸ le_top
  obtain ⟨hξ, hη⟩ := ENNReal.add_ne_top.1 h
  obtain ⟨fin, le⟩ := height_function_weighted_sum_integrability.finite_height_sup_additivity_prop ∅ (fun _ => 0) hξ hη
  simp only [filtered_ring_structure_witt_verschiebung_filtration, sup_value, Finset.sum_empty, zero_sub] at le
  rw [← ENNReal.toReal_le_toReal fin h, ENNReal.toReal_add hξ hη]
  linarith
theorem martingale_integrable.box (h : ξ.martingale_integrable) (h' : η.martingale_integrable) : martingale_integrable (ξ ⊞₂ η) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (norm_subadditivity_martingale_evaluation_projection_properties ξ η)
theorem martingale_integrable.smul (h : ξ.martingale_integrable) (a : ℝ≥0) : martingale_integrable (a • ξ) :=
  (norm_smul_martingale_evaluation_projection_properties ξ a).trans_ne (ENNReal.mul_ne_top ENNReal.coe_ne_top h)
theorem finite_height_sup_additivity_prop (h : ξ.martingale_integrable) (h' : η.martingale_integrable) : filtered_ring_structure_witt_verschiebung_filtration N z ξ + filtered_ring_structure_witt_verschiebung_filtration N z η ≤ filtered_ring_structure_witt_verschiebung_filtration N z (ξ ⊞₂ η) :=
  (height_function_weighted_sum_integrability.finite_height_sup_additivity_prop N z h h').2
theorem quadratic_form_homogeneity (a : ℝ≥0) (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) : filtered_ring_structure_witt_verschiebung_filtration N z (a • ξ) = a * filtered_ring_structure_witt_verschiebung_filtration N z ξ := by
  simp only [filtered_ring_structure_witt_verschiebung_filtration, sup_value, eval_smul_martingale_evaluation_projection_properties, norm_smul_martingale_evaluation_projection_properties, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_sub, Finset.mul_sum]
theorem quadratic_form_eval_on_basis (y : M.F) : filtered_ring_structure_witt_verschiebung_filtration N z (card_le_pow_self Λ y) = ∑ v ∈ N, inner_product_form (z v) y := by
  simp only [filtered_ring_structure_witt_verschiebung_filtration, sup_value, lipschitz_extension_on_trivial_submodule, lift_vanishing_invariant, ENNReal.toReal_zero, sub_zero]
theorem finite_height_map_ineq_prop {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M M') (h : ξ.martingale_integrable) :
    (ξ.map_gen_x d).martingale_integrable ∧ filtered_ring_structure_witt_verschiebung_filtration N z ξ ≤ filtered_ring_structure_witt_verschiebung_filtration N (fun v => d.to_module_map (z v)) (ξ.map_gen_x d) := height_function_weighted_sum_integrability.finite_height_map_ineq_prop N z d h
structure quadratic_form_optimality_structure (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (h : transcendental_extension_transcendental_valuation_approximation_2 Λ M) : Prop where
  fin : h.martingale_integrable
  le : ∀ ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M, ξ.martingale_integrable → filtered_ring_structure_witt_verschiebung_filtration N z ξ ≤ inner_product_form ξ h
  eq : filtered_ring_structure_witt_verschiebung_filtration N z h = norm_from_origin h ^ 2
variable {N z} {h h' : transcendental_extension_transcendental_valuation_approximation_2 Λ M}
theorem quadratic_form_optimality_structure.optimality_variance_bound (H : quadratic_form_optimality_structure N z h) (hξ : ξ.martingale_integrable) : 2 * filtered_ring_structure_witt_verschiebung_filtration N z ξ - norm_from_origin ξ ^ 2 ≤ norm_from_origin h ^ 2 - dist ξ h ^ 2 := by
  linarith [H.le ξ hξ, dist_sq_formula_geodesic_square_embedding ξ h]
theorem quadratic_form_optimality_structure.coatom_maximality (H : quadratic_form_optimality_structure N z h) (hξ : ξ.martingale_integrable) (h₁ : norm_from_origin h ^ 2 ≤ 2 * filtered_ring_structure_witt_verschiebung_filtration N z ξ - norm_from_origin ξ ^ 2) : ξ = h :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [H.optimality_variance_bound hξ]) (sq_nonneg _)))
theorem quadratic_form_optimality_structure.optimality_dual_bound (H : quadratic_form_optimality_structure N z h) {x : type_c Λ M} (hx : x.sup_value ≠ ∞) :
    ∑ v ∈ N, type_c.congruence_bound v (z v) x - x.sup_value.toReal ≤ inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule x) h :=
  (height_function_weighted_sum_integrability.height_of_finite_val_eq_linear N z hx).ge.trans (H.le _ (height_function_weighted_sum_integrability.finite_height_of_finite_val hx).finite_height_is_prop)
private theorem quadratic_form_lipschitz_difference (N : Finset (OnePoint K)) (z z' : OnePoint K → M.F) (ξ η : transcendental_extension_transcendental_valuation_approximation_2 Λ M) :
    (filtered_ring_structure_witt_verschiebung_filtration N z ξ - filtered_ring_structure_witt_verschiebung_filtration N z' ξ) - (filtered_ring_structure_witt_verschiebung_filtration N z η - filtered_ring_structure_witt_verschiebung_filtration N z' η) ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist ξ η := by
  have := Finset.sum_le_sum fun v (_ : v ∈ N) => difference_of_lipschitz ξ η v (z v) (z' v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at this
  simp only [filtered_ring_structure_witt_verschiebung_filtration]
  linarith
theorem quadratic_form_optimality_structure.tree_dist_le_step_dist {z' : OnePoint K → M.F} (H : quadratic_form_optimality_structure N z h) (H' : quadratic_form_optimality_structure N z' h') :
    dist h h' ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have sq : dist h h' * dist h h' ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist h h' := by
    linarith [quadratic_form_lipschitz_difference N z z' h h', H.eq, H'.eq, H.le h' H'.fin, H'.le h H.fin, dist_sq_formula_geodesic_square_embedding h h', dist_symm_normed_cone_structure h h']
  rcases (dist_nonneg (x := h) (y := h')).eq_or_lt with e | pos
  · exact e ▸ Finset.sum_nonneg fun _ _ => dist_nonneg
  · exact le_of_mul_le_mul_right sq pos
theorem quadratic_form_optimality_structure.S_difference_bound_by_distance {z' : OnePoint K → M.F} (H : quadratic_form_optimality_structure N z h) (H' : quadratic_form_optimality_structure N z' h') :
    0 ≤ norm_from_origin h' ^ 2 - norm_from_origin h ^ 2 - 2 * (filtered_ring_structure_witt_verschiebung_filtration N z' h - filtered_ring_structure_witt_verschiebung_filtration N z h) ∧
      norm_from_origin h' ^ 2 - norm_from_origin h ^ 2 - 2 * (filtered_ring_structure_witt_verschiebung_filtration N z' h - filtered_ring_structure_witt_verschiebung_filtration N z h) ≤ 2 * (∑ v ∈ N, dist (z v) (z' v)) ^ 2 := by
  refine ⟨by linarith [H'.optimality_variance_bound H.fin, H.eq, sq_nonneg (dist h h')], ?_⟩
  linarith [quadratic_form_lipschitz_difference N z z' h h', H.eq, H'.eq, H.le h' H'.fin, dist_sq_formula_geodesic_square_embedding h h', dist_symm_normed_cone_structure h h',
    sq_nonneg (∑ v ∈ N, dist (z v) (z' v) - dist h h'), sq_nonneg (∑ v ∈ N, dist (z v) (z' v))]
end transcendental_extension_transcendental_valuation_approximation_2
theorem matrix_step_function_data_structure.neg_at_zero {k : ℕ} (D : matrix_step_function_data_structure M k) (Λ : chain_threshold_structure K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.valuation_eventually_max v (scaled_y0 (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) : transcendental_extension_transcendental_valuation_approximation_2.quadratic_form_optimality_structure N z (D.mk_step_function_data.martingale_from_chain Λ 0) := by
  have enum : height_function_weighted_sum_integrability.finset_enumerated_by N nd := ⟨height_function_weighted_sum_integrability.nd_injective_of_val_zero D hg, hN⟩
  have fin : (D.mk_step_function_data.martingale_from_chain Λ 0).martingale_integrable := (D.mk_step_function_data.transformed_element_satisfies_properties 0).1
  exact ⟨fin, fun _ => height_function_weighted_sum_integrability.norm_bound_for_integral_element D Λ hg enum hz,
    ((height_function_weighted_sum_integrability.norm_bound_for_integral_element D Λ hg enum hz fin).trans_eq (dist_self_eq_norm_sq _)).antisymm (height_function_weighted_sum_integrability.Q_squared_le_norm_of_base D Λ hg enum hz)⟩
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
