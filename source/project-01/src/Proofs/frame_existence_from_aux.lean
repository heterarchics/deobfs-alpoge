import Proofs.irreducibility_framework
import Proofs.derivation_killing_submodule

set_option autoImplicit false

namespace ideal_saturation_main_theorems

theorem implication_chain_aux_to_frame_existence : auxiliary_data_spectral_sl2_analytic → irreducibility_data → local_ring_unit_property → valuation_reduction_lift := fun o _ _ N n d a b E J _ _ _ G hG hM => by
  obtain ⟨R, _, _, l, x, hl, ht, hS⟩ := derivation_killing_submodule.evaluation_2 o.sat (gen G) hM
  obtain ⟨e, γ, hγ⟩ := hM.canonical
  have hγ' := ((o.sat N E (gen G)).2.2.2.2.2.1 n a b e γ).1 hγ
  obtain ⟨S, hb⟩ := derivation_killing_submodule.integrality_gluing (n := n) o.sat o.gen o.derivation_axioms_2 o.derive x l hl G hG hS ht fun hx => by
    obtain ⟨w, c, h1, h2, -⟩ := hγ'.2 R _ x hx.1 hx.2
    exact ⟨w, h1, h2⟩
  obtain ⟨D, hD⟩ := (o.derivation_axioms_2 E R).2.1 n _ hb.1
  refine ⟨R, inferInstance, inferInstance, l, S, x, D, ⟨fun h => ?_, hS⟩, hl, ht, ?_, hb, hD⟩
  · simpa [hl] using congrFun h l
  · rw [← ht]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range x)

end ideal_saturation_main_theorems
