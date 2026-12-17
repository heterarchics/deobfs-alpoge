import Proofs.equiv_polynomial_axioms
import Proofs.number_field_ring_hom_mapping

set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField

namespace ideal_saturation_main_theorems.E

theorem namespace_theorem : auxiliary_data_spectral_sl2_analytic → environment_bundle → ring_injection_descent_property → complex_embedding_factorization → algebra_extension_valuation_bound := by
  rintro o _ fs ⟨c, hc, h⟩
  refine ⟨c, hc, fun σ s N n d a b K _ _ F h1 h2 h3 H hH hF => ?_⟩
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨D, k, e', G, γ, Z, d0, d1, hN, hG, hg, hα, morphism_evaluation_at_points, fourier_coefficient, pc⟩ := h σ s N n d a b K F h1 h2 h3 φ H hH hF
  refine ⟨D, d0, d1, fun L _ _ _ O hO => ?_⟩
  obtain ⟨j, ι, hι, e1, e2, phi_preserves_sum_condition⟩ := ring_hom_mapping_and_number_field_embeddings.ring φ O D hO
  obtain ⟨p1, p2⟩ := fs N n d a b k e' O ℂ _ ι Z (span_2 j G) hι (fun t ht => phi_preserves_sum_condition t (morphism_evaluation_at_points t ht)) fun i => (hG i).map j
  rw [ring_hom_mapping_and_number_field_embeddings.local_pairing_log, e1] at p1 p2
  obtain ⟨main_composite_result_height_bounds, γ₀, -, primrec2_pair_fst⟩ := p2 γ hN fourier_coefficient
  exact ⟨ring_hom_mapping_and_number_field_embeddings.exists_factor_nonzero_map _ O F D (fun α => (hF α).1) hα hO, gen (span_2 j G), ring_hom_mapping_and_number_field_embeddings.kernel_ideal_uniqueness o.logHeight_sum_bound O _ _ j e2 G F hg,
    o.good_prime_chain N _ O _ _ main_composite_result_height_bounds (p1 pc), e', γ₀, primrec2_pair_fst⟩

end ideal_saturation_main_theorems.E
