import Proofs.valuation_intermediate_field
import Proofs.transcendence_basis_embedding_2
import Proofs.compatible_algebra_extension

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.valuation_subring_algebra_extension_invariance
open IntermediateField GT reduction_valuation_roth Set MvPolynomial

theorem reduction_map_adjoin_preserved (to_function : derivation_approximation_framework.main_height_theorem_statement) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) : derivation_approximation_framework.height_multiplicative_transcendence_main_conjectures := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j exponential_growth_bound_height_bound_thue_siegel main_upper_bound_expression ge fr τ σ _ _ _ _ h_valuation_subring_6 u i z adjugate_times_eval un tb
  obtain ⟨height_data_distance, units_map_matrix, -, -, -, real_span_lie⟩ := valuation_extension_property_instance k F main_upper_bound_expression τ h_valuation_subring_6 u i adjugate_times_eval
  let _ : Algebra k h_valuation_subring_6 := ((algebraMap k F).codRestrict h_valuation_subring_6 height_data_distance.2).toAlgebra
  obtain ⟨L', _, _, _, _, j', fr'⟩ := to_function.2 k K exponential_growth_bound_height_bound_thue_siegel (IsLocalRing.ResidueField h_valuation_subring_6)
  obtain ⟨O, hc, hP, hs⟩ := existence_of_valuation_subring_with_properties j j' h_valuation_subring_6 (fun _ => rfl) ⟨IsLocalRing.residue h_valuation_subring_6, fun _ => rfl⟩
    (fun a h => (IsLocalRing.residue_eq_zero_iff a).2 ((h_valuation_subring_6.valuation_lt_one_iff a).2 h))
    (to_function.1 k F L K j exponential_growth_bound_height_bound_thue_siegel ge fr).2.1 (to_function.1 k _ L' K j' exponential_growth_bound_height_bound_thue_siegel ge fr').2.1
  have E : h_valuation_subring_6.valuation.IsEquiv (O.valuation.comap (algebraMap F L)) := Valuation.isEquiv_of_val_le_one (by
    intro x
    rw [h_valuation_subring_6.valuation_le_one_iff, Valuation.comap_apply, O.valuation_le_one_iff, ← hc]
    rfl)
  have le : ∀ a b, h_valuation_subring_6.valuation a ≤ h_valuation_subring_6.valuation b ↔ O.valuation (algebraMap F L a) ≤ O.valuation (algebraMap F L b) := E
  have lt : ∀ a, h_valuation_subring_6.valuation a < 1 ↔ O.valuation (algebraMap F L a) < 1 := fun a => by
    simpa only [map_one] using lt_iff_lt_of_le_iff_le (le 1 a)
  have family_restrict_to_inl : ∀ p ∈ Algebra.adjoin F (range j), ∃ a, O.valuation p = O.valuation (algebraMap F L a) := fun p hp => by
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (adjoin_in_span_of_basis j hp)
    obtain ⟨a, -, e, -⟩ := hs _ c.support c _ (Module.Basis.ofVectorSpace k K).linearIndependent
    exact ⟨a, e⟩
  refine ⟨O, hc, ⟨transcendence_basis_glue adjugate_times_eval.1 (dvr_transcendence_basis_embedding.transcendence_basis_from_generic fr.1 fr.2 tb), (lt _).1 adjugate_times_eval.2.1, fun P P0 ratio_le_sum_cross => ?_⟩,
    ⟨(map_ne_zero _).2 un.1, (lt _).1 un.2.1, fun x hx => ?_⟩, fun ι _ a f hf => ?_⟩
  · have w := (real_span_lie (IsLocalRing.ResidueField h_valuation_subring_6) (IsLocalRing.residue h_valuation_subring_6) (fun n => IsLocalRing.residue h_valuation_subring_6 ⟨u n.1, units_map_matrix _⟩)
      IsLocalRing.residue_surjective inferInstance (fun c => ⟨height_data_distance.2 c, rfl⟩) fun n => ⟨units_map_matrix _, rfl⟩).2
    obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P (Sum.map (Subtype.val : {n // n ≠ i} → τ) (id : σ → σ))
      (Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩) (by
        rintro (n | n) m
        · exact ⟨.inl ⟨n, fun e => ratio_le_sum_cross (e ▸ m)⟩, rfl⟩
        · exact ⟨.inr n, rfl⟩)
    have := hP {n // n ≠ i} σ (fun n => ⟨u n.1, units_map_matrix _⟩) z Q fun h => P0 (by
      rw [algebraicIndependent_iff.1 (transcendence_basis_glue w (dvr_transcendence_basis_embedding.transcendence_basis_from_generic fr'.1 fr'.2 tb)).1 Q h, map_zero])
    rw [aeval_rename, Sum.elim_comp_map]
    exact this
  · obtain ⟨p, hp, q, hq, rfl⟩ := mem_adjoin_iff_div.1 (fr.1.ge (mem_top (x := x)))
    obtain ⟨a, a_prime_decomposition⟩ := family_restrict_to_inl p hp
    obtain ⟨b, b_prime_decomposition⟩ := family_restrict_to_inl q hq
    have e : O.valuation (p / q) = O.valuation (algebraMap F L (a / b)) := by rw [map_div₀, map_div₀, map_div₀, a_prime_decomposition, b_prime_decomposition]
    rw [e] at hx ⊢
    exact (le _ _).1 (un.2.2 _ ((lt _).2 hx))
  · obtain ⟨a₀, h0, e, m⟩ := hs ι Finset.univ a f hf
    rw [e]
    refine le_antisymm ?_ (Finset.sup_le m)
    rcases h0 with rfl | ⟨l, rfl⟩
    · rw [map_zero, map_zero]; exact zero_le
    · exact valuation_le_sup_weight O (algebraMap F L ∘ a) l

end derivation_approximation_framework.valuation_subring_algebra_extension_invariance
