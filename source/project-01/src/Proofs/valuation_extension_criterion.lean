import Proofs.galois_kernel_transfer
import Proofs.valuation_subring_transfer

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth.flattening_exists
open MvPolynomial IntermediateField bounded_height_and_index
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {O V : ValuationSubring Ω} {E : IntermediateField k Ω} {m : ℕ}

theorem valuation_extension_criterion {O' : ValuationSubring Ω} {E' : IntermediateField k Ω} (hle : E ≤ E') (hO : Over k O)
    (G : Finset (MvPolynomial ι Ω)) (hG : coeffs_union_of_finset G ⊆ E) {x : ι → Ω} (h0 : ∀ g ∈ G, eval x g = 0)
    (hd : is_integral_multiple G {P | main_construction_polynomial_degree_height_tower P E ∧ eval x P = 0})
    (hc : ∀ a ∈ Algebra.adjoin k (coeffs_union_of_finset G), a ∈ O ∧ a ∈ O' ∧ (O.valuation a < 1 ↔ O'.valuation a < 1))
    {h : MvPolynomial ι k} (H : morphism_data_spectral_diophantine_framework E' O' x m h) : morphism_data_spectral_diophantine_framework E O x m h := by
  obtain ⟨V, ⟨h1, h2, w, h3⟩, h4⟩ := H
  have hR : ∀ r ∈ Algebra.adjoin k (coeffs_union_of_finset G), r ∈ E' := fun r hr => hle ((Algebra.adjoin_le hG : _ ≤ E.toSubalgebra) hr)
  refine valuation_transfer_property_galois_automorphism_kernel_invariance hO x w h fun j Q P a1 a2 a3 a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five => ?_
  let A : Subring Ω := E.toSubring ⊓ O.toSubring
  let c : k →+* A := (algebraMap k Ω).codRestrict A fun a => ⟨E.algebraMap_mem a, hO a⟩
  have hA : main_construction_polynomial_degree_height_tower (MvPolynomial.map (algebraMap k Ω) h ^ j * bind₁ (fun i => MvPolynomial.map (algebraMap k Ω) (w i)) Q - P)
      A := fun α => by
    obtain ⟨Q, rfl⟩ := exists_map_indexed A.subtype Q fun α => ⟨⟨_, a1 α, a2 α⟩, rfl⟩
    have e : ∀ T : MvPolynomial ι k, MvPolynomial.map (algebraMap k Ω) T =
      MvPolynomial.map A.subtype (MvPolynomial.map c T) := fun T => (MvPolynomial.map_map c A.subtype T).symm
    simp only [e]
    rw [← map_bind₁, ← map_pow, ← map_mul, coeff_sub, coeff_map]
    exact sub_mem (Subtype.property _) ⟨a3 α, (O.valuation_le_one_iff _).1 (a_le_t_minus_invR_times_J_with_Q α).le⟩
  obtain ⟨a, box_power, box_scalar_multiple⟩ := hd A (fun r hr => ⟨hG hr, (hc r (Algebra.subset_adjoin hr)).1⟩) _ ⟨fun α => (hA α).1, by
    rw [map_sub, map_mul, map_pow, eval_map_ring_hom_height_chain_conjectures, ← iterated_double_bound_ackermann_five, sub_eq_zero, ← funext fun a => eval_map_ring_hom_height_chain_conjectures x (w a)]
    exact congrArg _ (eval₂Hom_bind₁ _ _ _ _)⟩ hA
  exact coeff_valuation_bound_galois_automorphism_kernel_invariance G (fun r hr => hle (hG hr)) (fun r hr => ⟨(hc r hr).1, (h1 r (hR r hr)).2 (hc r hr).2.1,
    (hc r hr).2.2.trans (valuation_lt_one_iff_on_e h1 (hR r hr)).symm⟩) h2 h0 h3 h4 j Q P a a2 a_le_t_minus_invR_times_J_with_Q (fun g α => (box_power g α).2) box_scalar_multiple

end
end reduction_valuation_roth.flattening_exists
