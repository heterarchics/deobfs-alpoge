import Proofs.valuation_reduction_props_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem exists_nat_not_in_finset_vanishing_criterion_frame {k : Type} [Field k] [CharZero k] (T : Finset k) : ∃ l : ℕ, (l : k) ∉ T := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (T.preimage (Nat.cast : ℕ → k) Nat.cast_injective.injOn)
  exact ⟨l, by simpa using hl⟩

theorem pair_implication_from_axioms : pair_implication_galois_bound := by
  intro cl formal_derivative_of_bivariate_poly k K _ _ _ _ z hz
  have := alg_closed_char_zero_with_transcendental_ext.char_zero_k (k := k) K
  obtain ⟨j, hj⟩ : ∃ j, ∀ c, z j ≠ algebraMap k K c := by
    by_contra! h
    obtain ⟨x, hx, -⟩ := alg_closed_char_zero_with_transcendental_ext.finite_type_integral_finitely_generated (k := k) (F := K)
    have h1 : adjoin k (Set.range z) ≤ ⊥ := adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun j =>
      (h j).elim fun c hc => IntermediateField.mem_bot.mpr ⟨c, hc.symm⟩)
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp (h1 (hz ▸ IntermediateField.mem_top : x ∈ _))
    exact hx (isAlgebraic_algebraMap c)
  obtain ⟨D₀, h₀⟩ := cl.exists_derivation_unit k K _ hj
  let Z : Frame k K := ⟨z j, D₀, h₀⟩
  obtain ⟨l, hl⟩ := exists_nat_not_in_finset_vanishing_criterion_frame (Z.K.support.image fun y => y.val (z j))
  have h1 : z j - l ≠ 0 := sub_ne_zero.mpr (by simpa using hj l)
  obtain ⟨D, hD⟩ := cl.exists_derivation_unit k K (z j - l)⁻¹ fun c hc => hj (l + c⁻¹) (by simp [← hc])
  let Y : Frame k K := ⟨_, D, hD⟩
  obtain ⟨l', hl'⟩ := exists_nat_not_in_finset_vanishing_criterion_frame (Y.K.support.image fun y => -y.val (z j - l)⁻¹)
  let X : Frame k K := ⟨l' + (z j - l)⁻¹, D, by rw [map_add, hD, D.map_natCast, zero_add]⟩
  let B : Finset k := {1, 2} ∪ (X.K.support.filter fun y => y.upper_tail_sup 0 X.x).image fun y => y.val X.x
  have hB (c) : c ∈ B ↔ c = 1 ∨ c = 2 ∨ ∃ y : valuation_subring_data_reduced_basis_valuation k K, y.upper_tail_sup 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = c := by
    simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
      Finsupp.mem_support_iff, or_assoc, and_assoc, and_left_comm]
  refine ⟨j, l, l', X, B.card, fun i => B.equivFin.symm i, rfl, ⟨Subtype.val_injective.comp B.equivFin.symm.injective,
    ?_, fun y h h' => ⟨B.equivFin ⟨_, (hB _).mpr (.inr (.inr ⟨y, h, h', rfl⟩))⟩, by simp⟩, fun y => ?_⟩,
    fun i => ?_, fun i h => ?_⟩
  · exact (Finset.card_pair (by norm_num : (1 : k) ≠ 2)).ge.trans (Finset.card_le_card Finset.subset_union_left)
  · refine cl.multiplicative_to_additive_valuation k K y _ _ _ (y.val_mono_valuation_algebraic_properties_3 (m := 0) (by omega) (by simpa using y.zero_algebraMap cl.trivial_on_base l')) (.inr ?_)
    rw [y.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio h1]
    by_contra h
    have h2 := (formal_derivative_of_bivariate_poly k K Z y).2.2 1 (-l) one_ne_zero
    rw [one_smul, map_neg, map_natCast, ← sub_eq_add_neg] at h2
    change y.to_fin_conversion (z j - l) ≠ 0 → Z.K y = y.to_fin_conversion (z j - l) - 1 at h2
    exact hl (Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr (by omega),
      (compatibility_condition_extension_data_boundedness.is_reduction_of_one cl (.inr (by rw [map_natCast]; omega))).2⟩)
  · rcases (hB _).mp (B.equivFin.symm i).2 with h | h | h
    exacts [.inl ⟨1, by simpa using h⟩, .inl ⟨2, by simpa using h⟩, .inr h]
  · rcases (hB _).mp (B.equivFin.symm i).2 with h' | h' | ⟨y, parameter_y_at_least_one, y2, h_zero_set_cover⟩
    · exact one_ne_zero (h'.symm.trans h)
    · exact two_ne_zero (h'.symm.trans h)
    · have := (compatibility_condition_extension_data_boundedness.sub_2 cl ⟨parameter_y_at_least_one, h_zero_set_cover.trans h⟩ (.const cl (l' : k))).2
      exact hl' (Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr y2, by simpa [X, neg_eq_iff_eq_neg] using this⟩)

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
