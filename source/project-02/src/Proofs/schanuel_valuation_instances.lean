import Proofs.homogeneous_aeval_jacobian
import Proofs.discriminant_transfer
import Proofs.transcendental_schanuel
import Proofs.diophantine_height_bound_2
import Proofs.inverse_norm_integrability
import Proofs.line_derivative_integrability
import Proofs.holomorphic_change_of_vars
import Proofs.directional_derivative_analysis
import Proofs.smooth_cutoff_function
import Proofs.kernel_splitting_equiv
import Proofs.exterior_power_kahler
import Proofs.kahler_dual_derivations
import Proofs.wronskian_expansion_rules
import Proofs.derivation_wronskian_identities_2
import Proofs.wedge_base_change
import Proofs.derivation_ring_hom_compat
import Proofs.field_embedding_complex_2
import Proofs.transcendence_basis_extension
import Proofs.derivation_wronskian_integrality
import Proofs.valuation_decomposition_laws
import Proofs.kaehler_derivations_residue
import Proofs.derivation_residue_map
import Proofs.valuation_subring_wronskian
import Proofs.aeval_homogeneous_decomposition
import Proofs.homogeneous_aeval_scaling_2
import Proofs.homogenize_polynomial_degree
import Proofs.poly_fderiv_projective
import Proofs.poly_eval_smoothness
import Proofs.determinant_approximation
import Proofs.eval_ring_hom_props
import Proofs.evaluation_properties
import Proofs.root_value_derivations
import Proofs.transcendence_basis_restrict
import Proofs.valuation_tensor_decomposition
import Proofs.valuation_integral_element
import Proofs.kaehler_exterior_vandermonde
import Proofs.wronskian_transcendence
import Proofs.aux_nonvanishing_prop
import Proofs.opaque_valuation_result
import Proofs.valuation_aeval_membership
import Proofs.vandermonde_scalar_result
import Proofs.fiber_valuation_subring

open bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.height_valuation_transfer

namespace bounded_height_framework.schanuel_main

theorem monomial_instance : boundary_divisor_structure where
  monomial := kaehler_differential_span_property_instance
  equations := jacobian_criterion_property_instance
  differentials := height_valuation_transfer.monomial_instance.differentials
  parameters := simultaneous_bounds_inequalities_hold
  trdeg := exists_finite_dimensional_transcendence_basis
  centre := spec_map_valuation_centered
  discrete := valuation_factorization_main_result
  dvr_characterization_of_range := coordinate_ring_height_one_result coordinate_ring_property_assertion height_valuation_transfer.monomial_instance.height_one_valuation_membership_2 height_one_prime_is_valuation_subring_theorem
  dependent := valuation_ring_evaluation
  quotient_mk_xb_eq_one_and_sigma_vanishes := homogeneous_dehomogenization
  val_transfer_bound := valuation_bound_property_proof
  diagram_relation_equivalence_proof := diagram_relation_equivalence_proof
  characterization_of_diophantine_condition_proof := characterization_of_diophantine_condition_proof
  field_pair_property_characterization_proof := field_pair_property_characterization_proof

theorem seq_elem : valuation_subring_axioms where
  integrability_result := integrability_cover
  parts := integral_equiv_root_of_unity
  change := holomorphic_change_of_variables_formula
  h_antisymmetry := main_theorem_prop_b
  partition := convex_partition_smooth
  implicit := main_result_149
  wedge_well_defined := wedge_product_well_defined
  dual := dual_derivations_existence_2
  wedge_leibniz := wronskian_expansion_rules
  wedge_trace_identity := wronskian_derivation
  transport := alg_equiv_adjoin_integrality
  extend := approximate_derivation_valuation_extension
  embed := cardinality_embedding
  map_polynomial_to_complex := transcendence_basis_fraction_ring
  wedge_leibniz_implies_val_membership := prop_implication_d_holds
  split := lam_integral_main
  residueField := residue_derivations
  residue := main_theorem_33
  bounded := pi_adic_spanning_module
  main_result_279 := main_result_cone_prop_implication
  scale := aeval_homogeneous_scaling_2
  h_homogeneous_vanishing := homogenization
  dual_prop_1 := derivative_lift_properties
  witt_derivation_formula := implication_j_theorem
  transition := determinant_approximation
  h_atlas_condition := evaluation_is_ring_homomorphism
  overlap := evaluation_properties
  prop_implication_17 := prop_implication_n_holds
  instance_schanuel_main_2 := transcendence_basis_restriction
  root := tensor_decomposition_valuation_bound
  wronskian_bounds := valuation_implies_algebraic_main
  wedge := main_theorem_holds
  decompose := main_theorem_66
  instance_schanuel_main_3 := auxiliary_prop_1_nonvanishing
  instance_schanuel_main_4 := opaque_result_2
  valuation_membership := aeval_valuation_subring
  instance_schanuel_main_5 := main_result_100
  instance_schanuel_main_6 := main_result_section_2

theorem instance_schanuel_main_2 : vanishing_sum_under_integrality_hypothesis := (conclude_chain_from_structure monomial_instance seq_elem).1

theorem instance_schanuel_main_3 : nonvanishing_implies_not_algebraic_independent := (conclude_chain_from_structure monomial_instance seq_elem).2.1

theorem instance_schanuel_main_4 : valuation_data_structure_transcendence_setup := (conclude_chain_from_structure monomial_instance seq_elem).2.2.1

theorem instance_schanuel_main_5 : delta_condition_equivalence := (conclude_chain_from_structure monomial_instance seq_elem).2.2.2.1

theorem instance_schanuel_main_6 : condition_equivalence_schanuel_main := (conclude_chain_from_structure monomial_instance seq_elem).2.2.2.2

theorem no_dense_approximation_under_conditions (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K)
    (Δ : delta_structure X) (n : ℕ) (hΔ : admissible_system Δ n) (F : Type) [Field F] [NumberField F] [Algebra F L]
    (S : Finset (NumberField.FinitePlace F)) (h : IsDense X {y | number_field_solution_bound_height_valuation_transfer Δ S y}) :
    ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : _), good_position_condition Δ n m ω f :=
  have := (algebraMap L ℂ).charZero
  (instance_schanuel_main_5 L K X Δ n hΔ).1 ((admissible_implies_no_dense_specialization_height_valuation_transfer_2 L K X Δ n hΔ).1 F S h)

end bounded_height_framework.schanuel_main
