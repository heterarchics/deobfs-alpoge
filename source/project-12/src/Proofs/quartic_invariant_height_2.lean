import Proofs.field_parametrization
import Proofs.transcendence_conjectures

noncomputable section

namespace bounded_height_framework.quartic_invariant_dependence_conjectures

open NumberField IsDedekindDomain Height Module bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core

namespace quartic_invariant_height_bound

theorem ring_hom_preserves_quartic_invariant {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (u : Fin 4 → R) :
    f (quartic_invariant u) = quartic_invariant (f ∘ u) := by
  simp only [quartic_invariant, discriminant_like_poly_quartic_invariant_dependence_conjectures, Function.comp_apply, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem coprime_tuple_log_bound {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS : S.Finite) (a : Fin 4 → F) (hF : normalization_structure S a) : four_point_valuation_sum a ≤ fiber_card (· ∈ S) := by
  refine bounded_height_framework.valuation_dichotomy_main.Field.field_lemma_trivial.height_monotone_in_set _ _ hS ?_
  rintro v ⟨i, j, hj, hlt, hgt⟩
  by_contra boolean_component_weight
  rcases hF v boolean_component_weight j hj i with h | h
  · rw [h] at hlt; exact lt_irrefl _ hlt
  · exact absurd h (not_le.2 hgt)

end quartic_invariant_height_bound

theorem quartic_invariant_height_bound : hypothesis_chain_a_quartic_invariant_dependence_conjectures := by
  intro hT hO F _ _ S hS a hP hF
  rcases hT F a hP with h | h
  · left
    obtain ⟨j, hj⟩ := hO _ _ h
    refine ⟨j, ?_⟩
    have e : quartic_invariant ((fun i => algebraMap F (AlgebraicClosure F) (a i)) ∘ swap_properties j) =
        algebraMap F (AlgebraicClosure F) (quartic_invariant (a ∘ swap_properties j)) := by
      rw [quartic_invariant_height_bound.ring_hom_preserves_quartic_invariant]; rfl
    rw [e] at hj
    exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).1 hj
  · right
    have hw := quartic_invariant_height_bound.coprime_tuple_log_bound S hS a hF
    have h0 : (0 : ℝ) ≤ (ack 13 28 : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hw h0]

end bounded_height_framework.quartic_invariant_dependence_conjectures
