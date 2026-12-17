module
public import Proofs.compatible_valuation_extension
public import Proofs.compatible_ring_factorization

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer.height_one_spectrum_transfer_2
open Module

theorem algebraic_element_transfer_compatible_compatible_valuations_height_one_2 : algebraic_element_transfer_compatible_compatible_valuations_height_one_3 := by
  intro L K L₃ K₃ L' K' _ _ _ _ _ _ _ _ _ _ p q j c φ β hK hpq nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hφ hβ hfin
  subst hβ
  obtain ⟨f, hfq, hf⟩ := height_bound_base_change.derivation_induces_residue_derivation β c φ
    (field_extension_compatibility p q hK hpq nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat) hφ hfin
  exact ⟨f, hfq, hf.1, hf⟩

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer.height_one_spectrum_transfer_2
