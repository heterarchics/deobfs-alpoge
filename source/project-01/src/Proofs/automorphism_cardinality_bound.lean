import Proofs.specialization_height_bounds_2
import Proofs.galois_weierstrass_generic
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module derivation_frame_existence derivation_frame_existence.primcodable_structure ideal_saturation_main_theorems.E ideal_saturation_main_theorems.B ideal_saturation_main_theorems.C ideal_saturation_main_theorems.K.field_data

namespace ideal_saturation_main_theorems.L

theorem structure_gauge_data_implies_automorphism_cardinality_bound : structure_gauge_data → automorphism_cardinality_bound := by
  intro o
  obtain ⟨G, section_map_morphism_pullback, h⟩ := o.maps
  refine ⟨fun σ => G (σ + 1), section_map_morphism_pullback.comp Computable.succ, ?_⟩
  intro σ N n d K _ _ S hσ I R _ _ x g f
  obtain ⟨gt, T, ξ, a, b, c⟩ := C.height_bounds_and_monotonicity.from_avg o g f
  exact C.height_bounds_and_monotonicity.main_result_3_2.trans (h _ R (σ + 1) N _ ξ (by omega) ⟨T, fun A u => (a A u).trans (by omega), rfl⟩ b c R gt)

end ideal_saturation_main_theorems.L
