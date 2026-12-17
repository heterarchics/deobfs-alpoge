import Proofs.homogeneous_ideal_properties
import Proofs.ideal_saturation_transfer

set_option autoImplicit false

namespace ideal_saturation_main_theorems.W
open derivation_frame_existence.primcodable_structure

theorem dvr_factorization_pir : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → prime_ideal_factorization_property_ideal_theory_main := fun o _ _ _ _ _ _ _ _ _ φ G _ _ h n =>
  have m := chart_transition_maps.from_avg o.gen o.field o.prime_ideal_existence φ G h n
  ⟨_, m.1, m.2, fun _ => Iff.rfl⟩

end ideal_saturation_main_theorems.W
