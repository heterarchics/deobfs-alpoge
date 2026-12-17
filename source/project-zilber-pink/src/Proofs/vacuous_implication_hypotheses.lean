import Proofs.cohomological_bound_hypotheses
import Proofs.analytic_chart_group_action

set_option autoImplicit false
namespace cohomological_bound_hypotheses
open almost_complex_lattice_automorphic

def all_satisfying_implies_property : Prop := ∀ S, bounded_N_property S → number_theoretic_transfer S
def analytic_diophantine_approximation : Prop := ∀ _ : ∀ S, bounded_N_property S, main_subgroup_property
theorem hypotheses_imply_all_satisfying (ht : H.main_conjecture_chain_4) (sz : ∀ S, H.degree_bound_from_log_prime S) (max_distance : H.main_alternative_conclusion) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (sc_implies : matrix_quadratic_form_bounds.number_theoretic_transfer.existence_of_c_n) (cls : H.list_extension_existence) (s1 : H.def_family_of_subgroups true)
    (s2 : H.def_family_of_subgroups false) (eval_shift_hom : H.main_hypothesis_transcendence_main_hypotheses) (matrix_conjugate : lie_lattice_transfer_property_matrix_quadratic_form_bounds) (mk_indexed_function : ring_homomorphism_properties) (submatrix_2 : ∀ S, H.condition_one_x S) : all_satisfying_implies_property :=
  group_action_analytic_chart_data.galois_descent_main_group_action_analytic_chart_data ht sz max_distance le_H_plus_one_times_pi sc_implies cls s1 s2 eval_shift_hom matrix_conjugate mk_indexed_function submatrix_2
theorem sum_deriv_f_eval (g : composite_prop_bundle) (s : uniform_growth_bound) (h : all_satisfying_implies_property) : analytic_diophantine_approximation := fun e => s.elim fun S => g ⟨S, e S, h S (e S)⟩

end cohomological_bound_hypotheses
