import Proofs.homogeneous_ideal_properties
import Proofs.poly_coeff_ideal_bounds

open derivation_frame_existence.primcodable_structure
namespace ideal_saturation_main_theorems.W

theorem implication_chain_ideal_theory_main_2 : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → bounded_degree_nonvanishing_property_ideal_theory_main := fun _ e =>
  ⟨fun σ => (σ * σ + 1) ^ σ, ((e _ _).2 ((e _ _).2 ((e _ _).2 Computable.id Computable.id).2.1 (Computable.const 1)).1 Computable.id).2.2.1,
    fun σ c h _ _ _ _ _ _ G x t => tau_le_W.from_avg σ ((Fintype.card_fin c).trans_le h) G x t⟩
end ideal_saturation_main_theorems.W
