import Proofs.bounded_degree_composition
import Proofs.degree_bound_transfer_2
import Proofs.vanishing_ideal_approximation

set_option autoImplicit false
namespace transcendence_main_conjectures.main_existence_and_tower_bounds
open MvPolynomial
theorem main_existence_under_structural_hypotheses (dom : analytic_box_measure_dynamics.A.filter_map_eval_ratio) (K : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure) (r_log_bound : arithmetical_definability.construction_data_bounded_families_cusp_forms.godel_class_exists) (exs : arithmetical_definability.transfer_principle_families.transfer_principle_statement_transfer_principle_families) (prime_filter_conclusion : arithmetical_definability.prime_filter_property_arithmetical_definability) (generic_prime_ideal_filter_property : arithmetical_definability.generic_prime_ideal_condition_arithmetical_definability) : transcendence_main_conjectures.vanishing_implies_zero_property := by
  obtain ⟨L⟩ := r_log_bound
  refine (degree_bound_transfer.main_existence_and_tower_bounds.main_computable_bound_theorem K exs L dom prime_filter_conclusion generic_prime_ideal_filter_property fun _ _ _ _ => arithmetical_definability.vanishing_ideal_approximation.eventually_approximation_vanishing_ideal_approximation_2).imp fun g h => ⟨h.1, fun σ ι κ _ _ α π q w l hq hw => ?_⟩
  cases isEmpty_or_nonempty κ
  · exact fun x hx P hP => hx P (by rw [eq_C_of_isEmpty P, totalDegree_C]; exact Nat.zero_le _) hP
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin σ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin σ) (by rw [Fintype.card_fin]; omega)
  exact degree_bound_transfer.main_existence_and_tower_bounds.subgroup_map f s _ (Function.leftInverse_invFun s.injective) π q w (h.2 _ _ le_rfl α _ _ _ (fun a => (totalDegree_rename_le _ _).trans (hq a))
    ((totalDegree_rename_le _ _).trans hw))
end transcendence_main_conjectures.main_existence_and_tower_bounds
