import Proofs.period_map_existence
import Proofs.galois_action_degeneracy
import Proofs.symplectic_opaque_transfer
import Proofs.subalgebra_analytic_closure
import Proofs.adjoint_eigenvalue_lie
import Proofs.automorphic_transfer_chain
import Proofs.integer_matrix_closure
import Proofs.dimension_determinant_identity
import Proofs.volume_determinant_bound
import Proofs.symmetric_trace_block_extraction
import Proofs.rho_map_lie_relations
import Proofs.shimura_height_conclusion
import Proofs.siegel_parabolic_covering_3
import Proofs.opaque_zero_set_result

set_option autoImplicit false
namespace automorphic_transfer_framework.analytic_matrix_symplectic

theorem trivial_property_from_hypotheses_bundle (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) : germ_bijection_existence :=
  have pt := analytic_matrix_symplectic.special_mu_set a
  have b := quarter_min a.l.seminorm_axioms_2
  have t := opaque_triple_implication a b pt
  have f := lifted_char_poly_eval b a.l.seminorm_axioms_2 a.l.complex_conjugation_axioms_2 pt automorphic_data_structure_automorphic_equivariance_bounds.dimension_and_determinant_identity_holds
  exists_with_subfield_closure a (bounded_height_algebraic_element.exists_decomposition a y) b pt (is_compatible_galois_descent_and_valuation_bounds.arithmetic_condition_from_level_orbit_closure_and_subspace_codimension a pt t) f
    (main_result_step_two ⟨a.G.f.gram_det_bounds, a.G.f.diff_order_2, a.l.seminorm_axioms_2, a.l.symplectic_embedding_axioms_2, a.l.orbit_decomposition_axioms_2, a.l.complex_conjugation_axioms_2⟩ a.l.orbit_stabilizer_axioms_2 a.G.f.power_existence_subgroups a.b.hB1 a.b.ps_val_galois a.a.h_lattice_bound_3 b t f)
    (centralizing_element.embed_inr_to_complex a b pt t f automorphic_data_structure_automorphic_equivariance_bounds.rational_theta_series S.gamma_in_level3_implies_L_property) (Eq.lt_def_2 a b pt) (analytic_path_structure.holds_graded_complex_eigenspace_3 x.cone S.adic_lifting_conditions.local_analytic_chart_existence_holds S.gamma_in_level3_implies_L_property)
theorem implies_conjunction_from_bijection_existence (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (d : germ_bijection_existence) : main_property_implies_congruent_subgroup_and_dimension_bound := conclusion_analytic_matrix_symplectic
  (theta_series_lie_algebra.siegel_parabolic_covering.main_result_siegel_parabolic_covering_2 a.G.f a.l.seminorm_axioms_2 a.l.symplectic_embedding_axioms_2 a.l.orbit_decomposition_axioms_2 a.l.complex_conjugation_axioms_2 a.l.orbit_stabilizer_axioms_2 a.l.h_symplectic_axioms a.l.rational_pullback_bounds a.k.transfer_theta a.b.hB1 a.b.base_data_prop a.b.ps_val_galois a.b.exists_reduction_family_2
    a.b.sym_sub_nonempty a.b.transc_rank_props a.b.spectral_dim_formula a.a.h_lattice_bound_3)
  (theta_series_lie_algebra.siegel_parabolic_covering.opaque_main_result_conditional a.G.f a.l.seminorm_axioms_2 a.l.symplectic_embedding_axioms_2 a.l.orbit_decomposition_axioms_2 a.l.complex_conjugation_axioms_2 a.l.orbit_stabilizer_axioms_2 a.l.h_symplectic_axioms a.l.stabilizer_axioms_2 a.l.chart_existence a.l.analytic_range_containment_2 a.k.transfer_theta a.b.hB1 a.b.base_data_prop
    a.b.ps_val_galois a.b.sym_sub_nonempty a.b.transc_rank_props a.b.spectral_dim_formula a.a.h_lattice_bound_3) d
theorem implies_conjunction_from_full_hypotheses (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) : main_property_implies_congruent_subgroup_and_dimension_bound := implies_conjunction_from_bijection_existence a (trivial_property_from_hypotheses_bundle a x y)

end automorphic_transfer_framework.analytic_matrix_symplectic
