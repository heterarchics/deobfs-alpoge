module
public import Proofs.projection_contraction_props
public import Proofs.field_isometry_condition
public import Proofs.lattice_eval_orthogonal

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L) (p : place_type_measure_minkowski_constructions L)

theorem map_preserves_kernel_and_addition {u u' y : h.W.M.F} (hu : field_surj_onto h u) (hu' : field_surj_onto h u')
    (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u') (h0 : u ⊞₂ u' = 0) (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' y)
    (hr : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (h.field_map p u) (h.field_map p u')) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (h.field_map p u) (h.field_map p u') (h.field_map p y) ∧ inner_product_form (h.field_map p y) (h.field_map p u) = inner_product_form y u ∧
      h.field_map p (y ⊞₂ u) = h.field_map p y ⊞₂ h.field_map p u := by
  have key : ∀ a b : h.W.M.F, inner_product_form a b ≤ inner_product_form (h.field_map p a) (h.field_map p b) :=
    fun a b => (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ (fun S => (h.res p).preserves_lattice_configuration_box_element S) (h.res p).red_preserves_top_additive_combinatorics_sieve a b).1
  have transition_matrix_existence := (h_le_two_s_minus_t.step_partition_characterization y).1 hk
  have hle := hr.determinant_increases_distance (h.field_map p y)
  have h1 := key y u
  have h2 := key y u'
  have hip : inner_product_form (h.field_map p y) (h.field_map p u) = inner_product_form y u := by linarith
  refine ⟨(hr.step_partition_characterization _).2 (by linarith), hip, ?_⟩
  exact step_function_structure_entropy_decomposition_determinant.norm_preserving_implies_add_hom _ (fun S => (h.res p).preserves_lattice_configuration_box_element S) (h.res p).red_preserves_top_additive_combinatorics_sieve y u hip

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.pairing_frobenius_structure
