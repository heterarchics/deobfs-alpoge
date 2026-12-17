import Proofs.k_data_frame_bundle
import Proofs.kernel_transcendence_basis
set_option autoImplicit false

namespace ideal_saturation_main_theorems.K
open Set IntermediateField kernel_transcendence_basis

theorem K_implies : k_data_bundle_structure → valuation_aeval_commutes := fun o k E _ _ _ _ n r z D η f l _ h => by
  have := fg_top_iff.1 f.fg
  have : CharZero (const_nat_is_pred η) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have d := fun S y => ((o.derivation_axioms_2 (const_nat_is_pred η) E).1 S y).1
  obtain ⟨y, t⟩ := basis_repr_decomposition η f.tb l (fun g => (h g).elim fun P u => flat η u.1 u.2) d
  obtain ⟨D', u, -⟩ := (o.main_result_6_2 (const_nat_is_pred η) E (fg_top_iff.2 (.of_comp k _ E)) (Fin r) y t).1
  exact ⟨const_nat_is_pred η, y, D', fun _ m => m, fg_top_iff.2 (sub_2 _ f.tb), fun a m => mem_bot.2 ⟨⟨a, fun i => d ∅ a (m.tower_top _) (commutator_N_d η i) fun _ => False.elim⟩, rfl⟩, u⟩

end ideal_saturation_main_theorems.K
