import Proofs.bounded_degree_composition
import Proofs.nullstellensatz_degree_transfer

set_option autoImplicit false
theorem transcendence_main_conjectures.valuation_transfer_reindexing.complex_degree_bound_implies_universal : transcendence_main_conjectures.complex_implies_universal_degree := fun ⟨c, hc, H⟩ => ⟨c, hc, fun σ _ _ _ _ ι κ _ _ _ π q w l =>
  transcendence_main_conjectures.valuation_transfer_reindexing.index_type_constructor π (fun α q w => H σ ι κ α π q w l) q w⟩
