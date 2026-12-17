import Proofs.automorphism_valuation_transfer
import Proofs.automorphic_forms_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.E
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Filter Topology
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 lattice_reindexing_linear_maps integer_matrix_properties presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation)
open matrix_quadratic_form_bounds.number_theoretic_transfer (size_bound_class int_to_complex_polynomial zero_t matrix_to_complex rename_polynomial_with_factor analytic_function_algebraic_dependence exponential_growth_rate integrated fraction_ring_embedding lift_zmod_equidistribution_approximation filter_add_step fin_succ_equiv_apply)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {m₀ l Y : ℕ} {ζ : ℂ} {c₀ : Fin (C.r 3)} {g : main_structure_unitary_approximation_setup} (hx : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (R : e7_structure D g) {j : Bool}
  {v : upper_triangle_function g} (boolean_component_weight : v ∈ g.X)
include hx boolean_component_weight

theorem analytic_at_point_via_chart {f : vec_2 D.n ℝ → ℂ} (hf : f ∈ D.tempered_analytic_functions) : AnalyticAt ℂ (fun v => f (R.pt j v)) v :=
  let ⟨_, a, e⟩ := ((hx D).2.1 f hf.1).2.1
  ((a _ ⟨_, (R.mem j v boolean_component_weight).1, rfl⟩).comp_of_eq (R.analytic j v boolean_component_weight) rfl).congr
    ((g.op.eventually_mem boolean_component_weight).mono fun w b => (e _ (R.mem j w b).1).symm)
theorem analytic_at_U_component (Λ : AuxiliaryDataStructure C ζ m₀ l Y) (h0 : C.θ 3 (R.pt j v) c₀ ≠ 0) (a : Λ.A) : AnalyticAt ℂ (fun v => Λ.U c₀ (R.pt j v) a) v :=
  (analytic_at_point_via_chart hx R boolean_component_weight (Λ.jet_implies a)).fun_div ((analytic_at_point_via_chart hx R boolean_component_weight ((base_three_property_automorphism_valuation_transfer C).jet_implies c₀)).fun_pow _) (pow_ne_zero _ h0)

end almost_complex_lattice_automorphic.H.E
