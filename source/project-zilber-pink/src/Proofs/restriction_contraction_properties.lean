module
public import Proofs.galois_ideal_short_vector
import Proofs.matrix_map_height_identities
import Proofs.step_integral_lattice
import Proofs.step_integral_minimizer
import Proofs.step_function_lattice_metric
import Proofs.subobject_sup_inf_closure
import Proofs.submodule_coloring_predicate
import Proofs.matroid_entropy_localization
import Proofs.joint_measure_shifts
import Proofs.lattice_valuation_step
import Proofs.ball_truncation_lattice

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.restriction_element_map
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L) (p : transcendental_witness L) {y z : h.W.M.F}

theorem restriction_commutes_with_map (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : h.W.M.F) : h.field_map p (h.W.map_submodule_by_linear g y) = (h.A.res p.1.P).map_submodule_by_linear g (h.field_map p y) := by
  apply step_function_structure_entropy_decomposition_determinant.ext; funext a
  simp only [masking_structure.field_map, reduction_data_field_valuation_galois.field_map, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action]
  rw [h.truncation_pointwise_compatibility, h.truncation_pointwise_compatibility]
  exact h.commutes_with_action_lattice_configuration_box_element p.1.P p.2 p.1.ι g _

theorem map_preserves_lattice_configuration_box_element_3 (y : h.W.M.F) : (h.field_map p y).step_mean = y.step_mean ∧ p_adic_norm_formula (h.field_map p y) = p_adic_norm_formula y := by
  exact ⟨step_function_structure_entropy_decomposition_determinant.map_preserves_mean (h.res p).red (fun S => (h.res p).preserves_lattice_configuration_box_element S) (h.res p).red_top_is_top_ring_hom_reduction_properties y,
    (step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.map_distance_and_norm_preserved (h.res p).red (fun S => (h.res p).preserves_lattice_configuration_box_element S) (h.res p).red_top_is_top_ring_hom_reduction_properties y y).2⟩

theorem map_is_lipschitz_one_lattice_configuration_box_element (y z : h.W.M.F) : dist (h.field_map p y) (h.field_map p z) ≤ dist y z := by
  unfold masking_structure.field_map reduction_data_field_valuation_galois.field_map
  simpa using (step_function_structure_entropy_decomposition_determinant.map_lipschitz_one (h.res p).red (fun S => (h.res p).preserves_lattice_configuration_box_element S) (h.res p).red_top_is_top_ring_hom_reduction_properties).dist_le_mul y z

theorem field_ext_map_preserves_and {δ R : ℝ} :
    (step_function_threshold_probabilistic_independence_bounds y R → step_function_threshold_probabilistic_independence_bounds (h.field_map p y) R) ∧ (step_function_periodic_bounded y δ R → step_function_periodic_bounded (h.field_map p y) δ R) := by
  exact probabilistic_independence_bounds.order_iso_preserves_truncation_and (h.res p).red (fun S => (h.res p).preserves_lattice_configuration_box_element S) (h.res p).red_top_is_top_ring_hom_reduction_properties

theorem res_map_compatibility (x : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.exact_normal_structure) : h.field_map p (h.W.F x) = (h.A.res p.1.P).F x := by
  apply step_function_structure_entropy_decomposition_determinant.ext; funext a
  simp only [masking_structure.field_map, reduction_data_field_valuation_galois.field_map, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
  rw [h.step_agree x a hx, h.truncation_pointwise_compatibility, h.red_ext_eq p.1.P p.2 p.1.ι, ← h.A.res_map_compatibility p.1.P hx, matroid_structure_entropy_decomposition_determinant_3.red_step_commutes]

end additive_combinatorics_sieve.Field.restriction_element_map
