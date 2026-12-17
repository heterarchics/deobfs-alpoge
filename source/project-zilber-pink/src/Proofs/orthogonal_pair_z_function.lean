module
public import Proofs.field_integral_step
public import Proofs.integral_element_lattice
public import Proofs.step_value_cdf_limits
public import Proofs.submodule_relation_props

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem z_function_equality (c : step_function_structure_matrix_step_filtration_foundations M) {p : algebraic_closure_zmod P × algebraic_closure_zmod P} (hp : p ≠ 0) {p' : 𝔽 × 𝔽} (hp' : p' ≠ 0) :
    (Z.filtration_from_basis c p).measure_m_equals_opaque_constant = (c.box_sum_over_finite_set p').measure_m_equals_opaque_constant := by
  refine step_function_structure_entropy_decomposition_determinant.cdf_equality_from_limits (l := (⊤ : Filter Unit)) tendsto_const_nhds tendsto_const_nhds fun _ a => ?_
  show val (((Z.field_construction_from_M c).step_is p).to_module_map.step a) = val ((c.step_is p').to_module_map.step a)
  rw [step_function_props.step_eval_eq, step_function_props.step_eval_eq, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold, integral_element_structure.norm_of_eq_step_size _ hp, integral_element_structure.norm_of_eq_step_size _ hp']
  exact (Z.restrict_basis_properties (c.deg a)).2.1

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
