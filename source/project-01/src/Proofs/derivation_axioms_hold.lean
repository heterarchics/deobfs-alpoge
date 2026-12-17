import Proofs.jacobian_valuation_model
import Proofs.derivation_transcendence_extension

theorem derivation_frame_existence.derivation_axioms_hold : derivation_frame_existence.derivation_axioms := fun _ _ _ _ _ _ =>
  ⟨fun _ _ => ⟨fun a D h => derivation_frame_existence.rational_or_closure_prop.vanishing_lifting D h a, derivation_frame_existence.rational_or_closure_prop.adjoin_algebraic_of_algebraically_independent⟩, fun _ _ => derivation_frame_existence.rational_or_closure_prop.global_map, fun _ _ _ _ _ => ⟨derivation_frame_existence.rational_or_closure_prop.up, fun _ _ _ => derivation_frame_existence.rational_or_closure_prop.G_sum⟩⟩
