import Proofs.derivation_approximation
import Proofs.transcendence_basis_fg_2

set_option autoImplicit false
namespace derivation_approximation_framework.wronskian_resultant_transcendence_invariance
open IntermediateField

theorem add_levels : derivation_approximation_framework.main_conclusion_implication_derivation_approximation_framework := by
  classical
  intro lifted_char_poly_eval sub down wp ad k Ω R _ _ _ _ _ _ _ _
  have h : property_transfer_structure fun k K _ _ _ => GT.transcendence_basis_derivation_property k K := ⟨fun _ _ _ _ _ a => a.1, sub, down⟩
  refine transitive_over_algebraic_closure h (fun F _ _ fg => ?_) k Ω R
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure ℚ) F).injective
  refine bounded_le_A h F fun Ω R _ _ _ _ _ _ property_transfer_to_module a b => ?_
  obtain ⟨tangent_struct, n, t, -, -, -, tb, -⟩ := id a
  obtain ⟨cubic_polynomial_derivation_existence_localization, n', y, D, -, -, h_teichmuller_rep, du, -⟩ := id b
  exact ad F (wp F fg) Ω R (Fin n) (Fin n') t y D tangent_struct tb
    ⟨cubic_polynomial_derivation_existence_localization, h_teichmuller_rep, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ property_transfer_to_module b a

end derivation_approximation_framework.wronskian_resultant_transcendence_invariance
