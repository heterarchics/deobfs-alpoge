import Proofs.ultraproduct_fiber_transfer
import Proofs.frame_derivative_root

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework.unit_valuation_characterization_2

open reduced_basis_valuation Filter

theorem unit_valuation_zero_unit_valuation_characterization {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (hC : conjecture_bundle_reduced_basis_valuation)
    (Q : valuation_subring_data_reduced_basis_valuation k F) {a : F} (ha : a ≠ 0) (h1 : a ∈ Q.R) (h2 : a⁻¹ ∈ Q.R) : Q.to_fin_conversion a = 0 := by
  rw [hC.valuation_ring_char k F, Q.iff_le_valuation ha] at h1
  rw [hC.valuation_ring_char k F, Q.iff_le_valuation (inv_ne_zero ha), Q.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio ha] at h2
  omega

theorem ultraproduct_valuation_zero_eventually {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
    [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [∀ i, alg_closed_char_zero_with_transcendental_ext k (F i)]
    {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (hC : conjecture_bundle_reduced_basis_valuation) (hL : structure_good_function U φ Φ) {Q : ∀ i, valuation_subring_data_reduced_basis_valuation k (F i)}
    (hF : independent_pair_structure U Φ Q) (f : F₀) : ∀ᶠ i in U, (Q i).to_fin_conversion (Φ i f) = 0 := by
  by_cases hf : f = 0
  · filter_upwards [hL.hom.zero_2] with i hi
    rw [hf, hi, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero]
  · filter_upwards [hF f, hF f⁻¹, hL.hom.one_inv_x f, hL.hom.map_ne_zero_2 hf] with i h1 h2 h3 h4
    rw [h3] at h2
    exact unit_valuation_zero_unit_valuation_characterization hC (Q i) h4 h1 h2

end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework.unit_valuation_characterization_2

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework

open reduced_basis_valuation Filter

theorem main_theorem_implies_final_step : implication_to_final_step := by
  intro hC h_reverse h_preimage_covering I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL
  have h_proportionality := h_reverse I U k₀ F₀ k F φ Φ hL
  have pure_shimura_hypothesis := h_preimage_covering I U k₀ F₀ k F φ Φ hL
  choose Q hT hP huniq using pure_shimura_hypothesis
  have add_order_eq_n : ∀ P f, ∀ᶠ i in U, (Q P i).to_fin_conversion (Φ i f) = P.to_fin_conversion f := fun P f => by
    filter_upwards [(h_proportionality (Q P)).2 P (hT P) f, hP P] with i h h'
    rw [h.2.1, h', mul_one]
  have cubic_diophantine_bound_for_helper_fn : ∀ Q' : ∀ i, valuation_subring_data_reduced_basis_valuation k (F i), independent_pair_structure U Φ Q' ∨ ∃ P, ∀ᶠ i in U, Q' i = Q P i := fun Q' => by
    rcases (h_proportionality Q').1 with hF | ⟨P, hQ⟩
    · exact Or.inl hF
    · exact Or.inr ⟨P, huniq P Q' hQ⟩
  have : ∀ i, Nonempty (valuation_subring_data_reduced_basis_valuation k (F i)) := fun i => by
    have := hC.infinitely_many_valuations_2 k (F i)
    infer_instance
  refine ⟨fun i P => Q P i, ⟨add_order_eq_n, ?_, ?_, ?_, cubic_diophantine_bound_for_helper_fn, ?_⟩⟩
  · intro P n f
    filter_upwards [add_order_eq_n P f, hL.hom.map_eq_zero_iff_2 f] with i ho hz
    simp only [valuation_subring_data_reduced_basis_valuation.upper_tail_sup, ho, hz]
  · intro P f
    filter_upwards [(h_proportionality (Q P)).2 P (hT P) f] with i h
    exact h.2.2
  · intro P P' kernel_nonzero
    by_contra hc
    have he : ∀ᶠ i in U, Q P i = Q P' i := by
      filter_upwards [Ultrafilter.eventually_not.mpr hc] with i hi
      exact not_not.mp hi
    apply kernel_nonzero
    apply valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical
    ext f
    rw [hT P f, hT P' f]
    constructor
    · intro h
      filter_upwards [h, he] with i h1 h2
      rwa [← h2]
    · intro h
      filter_upwards [h, he] with i h1 h2
      rwa [h2]
  · intro f
    refine ultrafilter_eventually_forall U (fun i (Q' : valuation_subring_data_reduced_basis_valuation k (F i)) => Q'.to_fin_conversion (Φ i f) ≠ 0 → ∃ P, P.to_fin_conversion f ≠ 0 ∧ Q' = Q P i) ?_
    intro Q'
    rcases cubic_diophantine_bound_for_helper_fn Q' with hF | ⟨P, hQ⟩
    · filter_upwards [unit_valuation_characterization_2.ultraproduct_valuation_zero_eventually hC hL hF f] with i hi h
      exact absurd hi h
    · by_cases hf : P.to_fin_conversion f = 0
      · filter_upwards [add_order_eq_n P f, hQ] with i h1 h2 h3
        rw [h2, h1] at h3
        exact absurd hf h3
      · filter_upwards [hQ] with i hi _
        exact ⟨P, hf, hi⟩

end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework
