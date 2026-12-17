import Proofs.homogeneous_ideal_properties
import Proofs.ideal_field_point_existence
import Proofs.prime_ideal_generator_lift

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ideal_saturation_main_theorems.W

theorem smooth_cutoff_inverse : auxiliary_data_spectral_sl2_analytic → derivation_frame_existence.primcodable_structure.closure_under_arithmetic → entropy_admissibility → prime_ideal_factorization_property_ideal_theory_main → main_sieve_estimate := by
  intro o _ _ ld N n d a b K _ _ O I hO hM _ q G hG hr hz
  have := (ideal_theory_prime.height_one_ideal hM).1
  obtain ⟨L, _, ψ, ξ, hξ⟩ := trivial_type_class.build_monic_poly I
  exact ideal_theory_prime.from_avg o.sat o.gen o.unit_ratio_nonvanishing hM ψ ξ hξ G hG hr hz fun k _ φ ι κ x hx h0 =>
    ld N _ O k φ (G ∘ ι) κ x (fun j => hx.2 _ (Ideal.subset_span ⟨ι j, rfl⟩)) h0

end ideal_saturation_main_theorems.W
