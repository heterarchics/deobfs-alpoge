import Proofs.ultraproduct_fiber_transfer

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework

open Module reduced_basis_valuation Filter

namespace ultrafilter_limit_separation

theorem ultrafilter_limit_separates_points {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
    [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [alg_closed_char_zero_with_transcendental_ext k₀ F₀]
    [∀ i, alg_closed_char_zero_with_transcendental_ext k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i}
    {sp : ∀ i, valuation_subring_data_reduced_basis_valuation k₀ F₀ → valuation_subring_data_reduced_basis_valuation k (F i)} (L : conjecture_bundle_reduced_basis_valuation) (homogeneous_submodule_as_span : ideal_transfer_structure U φ Φ sp)
    {Q : ∀ i, valuation_subring_data_reduced_basis_valuation k (F i)} (hQ : independent_pair_structure U Φ Q) (P : valuation_subring_data_reduced_basis_valuation k₀ F₀) : ∀ᶠ i in U, Q i ≠ sp i P := by
  obtain ⟨f, hf⟩ : ∃ f, f ∉ P.R := by
    by_contra h
    exact P.ne_top (eq_top_iff.mpr fun a _ => not_not.mp fun ha => h ⟨a, ha⟩)
  have hf' : ¬ P.upper_tail_sup 0 f := fun h => hf ((L.valuation_ring_char k₀ F₀ P f).mpr h)
  filter_upwards [hQ f, homogeneous_submodule_as_span.ge P 0 f] with i h1 h2 h3
  rw [h3, L.valuation_ring_char k (F i)] at h1
  exact hf' (h2.mp h1)

end ultrafilter_limit_separation

open ultrafilter_limit_separation in
theorem conjunction_c_holds : implication_to_result := by
  intro L h_ae_linear h_roth_theorem h_gen_result I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_intro_130 X₀ X sp hx homogeneous_submodule_as_span w
  obtain ⟨hK, hk_submodule, hg⟩ := h_roth_theorem I U k₀ F₀ k F φ Φ h_intro_130 X₀ X sp hx homogeneous_submodule_as_span
  have kernel_nonzero : ∀ i, Nonempty (valuation_subring_data_reduced_basis_valuation k (F i)) := fun i =>
    have := L.infinitely_many_valuations_2 k (F i); inferInstance
  have hA : ∀ q ∈ X₀.R w 0, ∀ᶠ i in U, Φ i q ∈ (X i).R w 0 := by
    intro q hq
    have hq' : ∀ P : valuation_subring_data_reduced_basis_valuation k₀ F₀, P.upper_tail_sup (-((w : ℤ) • X₀.K + 0) P) q :=
      (L.valuation_ring_membership k₀ F₀ _ q).mp hq
    have key : ∀ Q : ∀ i, valuation_subring_data_reduced_basis_valuation k (F i),
        ∀ᶠ i in U, (Q i).upper_tail_sup (-((w : ℤ) • (X i).K + 0) (Q i)) (Φ i q) := by
      intro Q
      rcases homogeneous_submodule_as_span.all Q with hQ | ⟨P, hP⟩
      ·
        have hS : ∀ᶠ i in U, ∀ P ∈ X₀.K.support, Q i ≠ sp i P :=
          (Filter.eventually_all_finset _).mpr fun P _ => ultrafilter_limit_separates_points L homogeneous_submodule_as_span hQ P
        filter_upwards [hS, hk_submodule, hQ q] with i h1 h2 h3
        have h0 : (X i).K (Q i) = 0 := by
          by_contra h
          obtain ⟨P, hP, hPQ⟩ := h2 (Q i) h
          exact h1 P (Finsupp.mem_support_iff.mpr hP) hPQ
        simp only [add_zero, Finsupp.smul_apply, h0, smul_zero, neg_zero]
        exact (L.valuation_ring_char k (F i) (Q i) _).mp h3
      · filter_upwards [hP, hK P, homogeneous_submodule_as_span.ge P (-((w : ℤ) • X₀.K + 0) P) q] with i h1 h2 h3
        rw [h1]
        simp only [add_zero, Finsupp.smul_apply] at h3 hq' ⊢
        rw [h2]
        exact h3.mpr (hq' P)
    filter_upwards [ultrafilter_eventually_forall U (fun i (Q : valuation_subring_data_reduced_basis_valuation k (F i)) =>
    Q.upper_tail_sup (-((w : ℤ) • (X i).K + 0) Q) (Φ i q)) key] with i hi
    exact (L.valuation_ring_membership k (F i) _ _).mpr hi
  refine ⟨hA, fun hg2 hw r f hf => ?_⟩
  obtain ⟨hli, h_deformation⟩ := hf
  have hdim : ∀ (K' : Type) [Field K'] [Algebra k K'] [alg_closed_char_zero_with_transcendental_ext k K'] (Y : Frame k K'),
      genus_2 k K' = genus_2 k₀ F₀ → finrank k (Y.R w 0) = finrank k₀ (X₀.R w 0) := by
    intro K' _ _ _ Y h_fiberwise_renaming
    obtain ⟨-, h1, h2⟩ := h_gen_result k K' Y w (h_fiberwise_renaming ▸ hg2)
    obtain ⟨-, obtain_result_7, h_memlp⟩ := h_gen_result k₀ F₀ X₀ w hg2
    rcases Nat.lt_or_ge w 2 with h | h
    · have : w = 1 := by omega
      rw [h1 this, obtain_result_7 this, h_fiberwise_renaming]
    · rw [h2 h, h_memlp h, h_fiberwise_renaming]
  have hr : finrank k₀ (X₀.R w 0) = r := by
    rw [← h_deformation, finrank_span_eq_card hli, Fintype.card_fin]
  filter_upwards [h_ae_linear I U k₀ F₀ k F φ Φ h_intro_130 r f hli, hg, (Filter.eventually_all.mpr fun j =>
    hA (f j) (h_deformation ▸ Submodule.subset_span ⟨j, rfl⟩))] with i h1 h2 h3
  refine ⟨h1, ?_⟩
  have := (h_gen_result k (F i) (X i) w (h2 ▸ hg2)).1
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr h3)
  · rw [finrank_span_eq_card h1, Fintype.card_fin, hdim (F i) (X i) h2, hr]

end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework
