import Proofs.periodic_approx_descent

set_option autoImplicit false
namespace combined_hypotheses_implications
open fast_growing_bounds_algebraic fast_growing_bounds_algebraic.J combined_hypotheses_consequences
theorem proposition_transfer_via_combined_hypotheses (h : zeta_frobenius_hypotheses.combined_hypotheses_zeta_frobenius_hypotheses_2) {P : Prop} (k : ∀ F, sufficient_hypotheses_structure F → irreducible_triple_structure.transfer_from_height_to_finiteness F → P) : P :=
  have o : axiom_bundle := ⟨h⟩
  (universal_constructible_structure_exists (prop_of o)).elim fun S n => use 14 fun F e g l => k (iterate_99^[900] F)
    ⟨⟨ad_cubic_commute.at g l 900, iterate_F_bounded_by_ack18 e 900⟩, prop_of o, (prop_at_one_3 o).at g l 900, (mod13_index802_property o S n).at g l 900, (existence_result_index14_bound817 o S n).at g l 900⟩
    ((opaque_predicate_at_index_798 o).at g l 900)
end combined_hypotheses_implications
