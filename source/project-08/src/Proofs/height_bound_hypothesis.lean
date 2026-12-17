module
public import Proofs.composition_height_bound
public import Proofs.galois_torsion_coords
public import Proofs.symplectic_matrix_order
public import Proofs.trace_zero_matrix_order
public import Proofs.galois_torsion_valuation_2
public import Proofs.height_log_prime_bound
public import Proofs.valuation_multiplicative_properties
public import Proofs.galois_torsion_endomorphism

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4

theorem height_bound_hypothesis_chain_holds : hypothesis_chain_for_height_bound :=
  fun hlocal hbasis h_intro_var_7 h_local bounded_dep_constant h_infimum_2 h_extra_14 =>
    composition_theorem_height_bound
      (combined_hypotheses_chain_implies_main hlocal hbasis (main_implication_hypothesis hbasis) matrix_order_p_implies_identity_main)
      height_bound_by_log_p_holds
      (conjecture_implication_chain_modular_forms_eisenstein_galois_2 (discriminant_divisibility_conjecture hbasis h_intro_var_7)
        (main_implication_hypothesis hbasis) matrix_order_three_implies_identity_main h_local bounded_dep_constant h_infimum_2 h_extra_14)

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
