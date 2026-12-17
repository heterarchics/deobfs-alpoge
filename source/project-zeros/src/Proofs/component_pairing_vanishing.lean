module

public import Proofs.filtration_partial_truncation
public import Proofs.quotient_seminorm_projection
public import Proofs.submodule_measure_validity
public import Proofs.bracket_decomposition_multiplicity

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.zero_vanishing_error_bound.component_vanishing_pairing
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem component_vanishes_component_vanishing_pairing {x : h.W.M.F} (hx : is_nonpositive_on_special_set x) : x.step_mean = 0 := by
  have hc : global_stabilizer ((0 : h.W.M.F).translate_step 1) := fun g => by
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.commutes_with_group_action, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, smul_zero_eq_zero_indexed_family_kernel_3]
  have e := step_function_structure_entropy_decomposition_determinant.pairing_add_const_left x 0 1
  have e0 := (h.zero_iff_projection_zero _).1 hx _ hc
  rw [inner_zero_right_normed_cone_structure_3] at e
  linarith

theorem pairing_invariant_when_component_zero {x : h.W.M.F} (hx : x.step_mean = 0) (y : h.W.M.F) : inner_product_form x.is_rat_of y.is_rat_of = inner_product_form x y := by
  have hm := additive_combinatorics_sieve.Field.submodule_measure_validity.sub_unit_trivial h
  rw [additive_combinatorics_sieve.Field.height_step_function.bracket_decomposition.bracket_dual_decomposition hm, additive_combinatorics_sieve.Field.height_step_function.bracket_decomposition.bracket_decomposition_unit_multiplicity hm, hx, zero_mul, sub_zero]

end spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.zero_vanishing_error_bound.component_vanishing_pairing

end
