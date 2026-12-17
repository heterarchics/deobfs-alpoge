import Proofs.tangent_space_lie_algebra
import Proofs.theta_series_fiber

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework
open almost_complex_lattice_automorphic augmented_filter_structure theta_series_lie_algebra

theorem alg_indep_from_vanishing : theorem_main_4_statement := by
  intro co matrix_compatibility_under_map wz ar em monomial_to_poly _ _ galois_span S sp inverse_map_roundtrip g
  refine chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (wz S g) (ar S g)) (em S g)) (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (monomial_to_poly g) (galois_span g)) (chain_threshold_structure.tower_le_prod (sp g) (inverse_map_roundtrip g)))) ?_
  rintro M M0 ⟨⟨⟨wz, ar⟩, em⟩, ⟨monomial_to_poly, galois_span⟩, sp, inverse_map_roundtrip⟩ r 𝔲 𝒟 h3 B
  have f : ∀ a : separating_model_data g M, Nonempty (pair_nb_condition S a) := fun a => by
    have b := ((S.C a.B.D).base M M0 h3).1
    obtain ⟨𝒯, m⟩ := (monomial_to_poly a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b).1
    obtain ⟨ζ, z, s⟩ := sp a.r a.𝔲 a.𝒟 h3 a.B
    exact ⟨⟨𝒯, ζ, m, s, z, galois_span a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b, inverse_map_roundtrip a.r a.𝔲 a.𝒟 h3 a.B⟩⟩
  exact matrix_compatibility_under_map _ (fun a => (f a).some.closure_transfer_across_spans) ⟨r, 𝔲, 𝒟, B⟩ (co _ _ fun a => ⟨wz h3 _ a, ar h3 _ a⟩) (em h3 _ _)
end automorphic_transfer_framework
