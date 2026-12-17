module
public import Proofs.galois_ideal_height_bound
import Proofs.matrix_map_height
import Proofs.step_integral_lattice
import Proofs.step_integral_minimizer
import Proofs.step_function_lattice_metric
import Proofs.subobject_sup_inf_closure
import Proofs.submodule_coloring_predicate
import Proofs.matroid_entropy_localization
import Proofs.joint_measure_shifts
import Proofs.lattice_valuation_step
import Proofs.ball_truncation_lattice

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.restriction_element_map
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L) (p : place_type_measure_minkowski_constructions L) {y z : h.W.M.F}

theorem restriction_commutes_with_map (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : h.W.M.F) : h.field_map p (h.W.cyclic_permutation g y) = (h.A.res p.1.P).cyclic_permutation g (h.field_map p y) := by
  apply step_function_structure_entropy_decomposition_determinant.ext; funext a
  simp only [masking_structure.field_map, reduction_data_field_valuation_galois.field_map, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action]
  rw [h.truncation_pointwise_compatibility, h.truncation_pointwise_compatibility]
  exact h.commutes_with_action_lattice_configuration_box_element p.1.P p.2 p.1.ι g _

theorem restriction_preserves_invariants (y : h.W.M.F) : (h.field_map p y).step_mean = y.step_mean ∧ norm_from_origin (h.field_map p y) = norm_from_origin y := by
  exact ⟨step_function_structure_entropy_decomposition_determinant.map_preserves_mean (h.res p).red (fun S => (h.res p).preserves_lattice_configuration_box_element S) (h.res p).red_preserves_top_additive_combinatorics_sieve y,
    (step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.map_distance_and_norm_preserved (h.res p).red (fun S => (h.res p).preserves_lattice_configuration_box_element S) (h.res p).red_preserves_top_additive_combinatorics_sieve y y).2⟩

theorem restriction_is_contraction (y z : h.W.M.F) : dist (h.field_map p y) (h.field_map p z) ≤ dist y z := by
  unfold masking_structure.field_map reduction_data_field_valuation_galois.field_map
  simpa using (step_function_structure_entropy_decomposition_determinant.map_lipschitz_one (h.res p).red (fun S => (h.res p).preserves_lattice_configuration_box_element S) (h.res p).red_preserves_top_additive_combinatorics_sieve).dist_le_mul y z

theorem field_ext_map_preserves_and {δ R : ℝ} :
    (step_function_threshold_probabilistic_independence_bounds y R → step_function_threshold_probabilistic_independence_bounds (h.field_map p y) R) ∧ (step_function_periodic_bounded y δ R → step_function_periodic_bounded (h.field_map p y) δ R) := by
  exact probabilistic_independence_bounds.order_iso_preserves_truncation_and (h.res p).red (fun S => (h.res p).preserves_lattice_configuration_box_element S) (h.res p).red_preserves_top_additive_combinatorics_sieve

theorem res_map_compatibility (x : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.is_admissible_path_admissible_path_inner_product) : h.field_map p (h.W.F x) = (h.A.res p.1.P).F x := by
  apply step_function_structure_entropy_decomposition_determinant.ext; funext a
  simp only [masking_structure.field_map, reduction_data_field_valuation_galois.field_map, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
  rw [h.step_agree x a hx, h.truncation_pointwise_compatibility, h.red_ext_eq p.1.P p.2 p.1.ι, ← h.A.res_map_compatibility p.1.P hx, matroid_structure_entropy_decomposition_determinant_3.red_step_commutes]

end additive_combinatorics_sieve.Field.restriction_element_map
