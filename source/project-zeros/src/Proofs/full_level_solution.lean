module

public import Proofs.p_adic_approximation_distance
public import Proofs.transvection_support_reduction
public import Proofs.minkowski_height_main
public import Proofs.swap_finsupp_equiv
public import Proofs.unit_approximation_cocycle
public import Proofs.witt_vector_commutation
public import Proofs.line_bundle_transfer
public import Proofs.line_bundle_action_property
public import Proofs.minkowski_existence
public import Proofs.transport_condition_sl
public import Proofs.transport_encoding_padic

@[expose] public section

namespace spectral_character_approximation.witt_vector_p_adic_framework
open spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals

theorem exists_solution : universally_quantified_predicate fun S U lam m => ∃ ξ, full_level_property S U lam m ξ := by
  intro p _ _ W _ D S U lam m hU hI ok
  have odd : p ≠ 2 := by have := S.prime_bound_2; omega
  have lines : forall_prime_ne_two_predicate fun X => Nonempty (witt_vector_line_structure X) := fun p _ m Ω κ X h =>
    nonempty_transfers_to_line_bundle instance_of_algebraic_number_theory_minkowski special_linear_group_generation_placeholder main_result_module_algebraic_number_theory_minkowski_3 p m Ω κ X h
      (main_result_algebraic_number_theory_minkowski_2 instance_of_algebraic_number_theory_minkowski p m Ω κ X h (main_theorem_module_witt_vector_fundamentals p m Ω κ X h) (property_beta_holds p m Ω κ X h))
  obtain ⟨ξ, hξ⟩ := main_result instance_of_algebraic_number_theory_minkowski line_bundle_action_property_instance lines p W D S U lam m hU hI ok
  have ex := S.exact hU hI ok (m + 1)
  exact ⟨ξ, hξ, transport_condition_implies_encoding_properties instance_of_algebraic_number_theory_minkowski p _ _ _ ξ _ m.succ_pos odd ex hξ.1
    (xi_implies_transport_condition_algebraic_number_theory_minkowski special_linear_group_generation_placeholder main_result_module_algebraic_number_theory_minkowski_3 p _ _ _ ξ _ m.succ_pos odd ex hξ.1)⟩

end spectral_character_approximation.witt_vector_p_adic_framework
