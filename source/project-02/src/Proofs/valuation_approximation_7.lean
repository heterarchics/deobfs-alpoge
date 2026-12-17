import Proofs.valuation_finitary_sum_properties
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module
open scoped NNReal Classical

private theorem valuation_zero_at_zero_valuation_residue_field_approximation {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (cl : conjecture_bundle_reduced_basis_valuation)
    (P : valuation_subring_data_reduced_basis_valuation k F) : P.val 0 = 0 := (P.val_eq_zero_iff_nonunit cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem nonzero_valued_implies_nonzero_argument {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    {P : valuation_subring_data_reduced_basis_valuation k F} {a : F} (h : P.to_fin_conversion a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_alt_zero_maps_to_zero

private theorem periodic_weight_sum_decomposition {α : Type} (r : α → α → Prop) (Z : Finset α) (a₀ : α) (h₀ : a₀ ∈ Z) (refl : ∀ a ∈ Z, r a a)
    (symm : ∀ a a', r a a' → r a' a) :
    ∃ R ⊆ Z, a₀ ∈ R ∧ (∀ a ∈ R, ∀ a' ∈ R, r a a' → a = a') ∧ ∀ a' ∈ Z, ∃ a ∈ R, r a a' := by
  obtain ⟨R, ⟨h1, h2, h3⟩, hmax⟩ := Set.exists_max_image
    {R : Finset α | R ⊆ Z ∧ a₀ ∈ R ∧ ∀ a ∈ R, ∀ a' ∈ R, r a a' → a = a'} Finset.card
    (Z.powerset.finite_toSet.subset fun R hR => by simpa using hR.1) ⟨{a₀}, by simp [h₀]⟩
  refine ⟨R, h1, h2, h3, fun a' ha' => ?_⟩
  by_contra h
  have hn : a' ∉ R := fun hh => h ⟨a', hh, refl _ ha'⟩
  have := hmax (insert a' R) ⟨Finset.insert_subset ha' h1, Finset.mem_insert_of_mem h2, fun x hx y hy hxy => by
    rcases Finset.mem_insert.1 hx with rfl | hx' <;> rcases Finset.mem_insert.1 hy with rfl | hy'
    · rfl
    · exact absurd ⟨y, hy', symm _ _ hxy⟩ h
    · exact absurd ⟨x, hx', hxy⟩ h
    · exact h3 x hx' y hy' hxy⟩
  rw [Finset.card_insert_of_notMem hn] at this
  omega

theorem main_result_finset_sum_bound_hypotheses : finset_sum_bound_conditional := by
  intro cl hC hCe hD L Ω F _ _ _ _ _ _ b S V hb hV X B f β₀ hT hβ₀
  have cover_data_lift_frame_transfer := hC L Ω F b S V hb hV f hT.full
  have reduced_coordinate : ∀ y : valuation_subring_data_reduced_basis_valuation Ω F, ∃ β, V.is_wth_power_form f β ∧ (X.K y ≠ 0 → V.height_function_structure_valuation_module_main_theorems b f β y) := fun y => by
    by_cases h : X.K y = 0
    · exact ⟨β₀, hβ₀, fun h' => absurd h h'⟩
    · obtain ⟨h1, h2⟩ := hT.of_target y fun hy => hT.restricted_degree y hy h
      obtain ⟨β, hβ⟩ := (hCe L Ω F b S V hb hV f hT.full).1 y h1 h2
      exact ⟨β, hβ.1, fun _ => hβ⟩
  choose c hc hc' using reduced_coordinate
  let W : Finset S.dependent_pair_type := Finset.univ.sigma fun i => (S.X i).K.support
  have hW : ∀ γ, γ ∈ W ↔ S.index_degree γ ≠ 0 := fun γ => by simp [W, galois_frame_structure.index_degree]
  have morphism_evaluation_at_points : ∀ γ ∈ insert β₀ (X.K.support.image c ∪ W.filter (V.is_wth_power_form f)), V.is_wth_power_form f γ := fun γ hγ => by
    rcases Finset.mem_insert.1 hγ with rfl | hγ
    · exact hβ₀
    rcases Finset.mem_union.1 hγ with h | h
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 h
      exact hc y
    · exact (Finset.mem_filter.1 h).2
  obtain ⟨R, hR, h₀, hap, cubic_diophantine_bound_for_helper_fn⟩ := periodic_weight_sum_decomposition (V.affine_line_cover_data Ω f) _ β₀ (Finset.mem_insert_self _ _)
    (fun γ hγ => germ_reflexive V (morphism_evaluation_at_points γ hγ)) fun _ _ => germ_symmetric
  refine ⟨R, h₀, ⟨fun γ hγ => morphism_evaluation_at_points γ (hR hγ), hap⟩, ?_, ?_⟩
  · unfold valuation_reduction_data_reduced_basis_valuation.up
    rw [← cl.rank_formula_3 Ω F X, Finset.sum_congr rfl fun β _ => (tsum_finite_support_eq_finset_sum (V.height_function_structure_valuation_module_main_theorems b f β) X.K X.K.support
      fun y _ h => Finsupp.mem_support_iff.2 h).trans (Finset.sum_filter _ _), Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨β, hβ, hg⟩ := cubic_diophantine_bound_for_helper_fn (c y) (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem c hy)))
    have h1 : V.height_function_structure_valuation_module_main_theorems b f β y := (cover_data_lift_frame_transfer.transition_invariant_iff _ _ _ (hc' y (Finsupp.mem_support_iff.1 hy))).2 (germ_symmetric hg)
    rw [Finset.sum_eq_single_of_mem β hβ fun γ hγ kernel_nonzero => if_neg fun h =>
      kernel_nonzero (hap _ hγ _ hβ ((cover_data_lift_frame_transfer.transition_invariant_iff _ _ _ h).1 h1)), if_pos h1]
  · have e : ∑ i, (2 * (genus_2 L (S.K i) : ℤ) - 2) = ∑ γ ∈ W, S.index_degree γ := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun i _ => (cl.rank_formula_3 L _ (S.X i)).symm
    unfold valuation_reduction_data_reduced_basis_valuation.val_tendsto_inf
    rw [e, Finset.sum_congr rfl fun β _ => (tsum_finite_support_eq_finset_sum (V.affine_line_cover_data Ω f β) S.index_degree W
      fun γ _ h => (hW γ).2 h).trans (Finset.sum_filter _ _), Finset.sum_comm]
    refine Finset.sum_le_sum fun γ hγ => ?_
    by_cases h : V.is_wth_power_form f γ
    · obtain ⟨β, hβ, hg⟩ := cubic_diophantine_bound_for_helper_fn γ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hγ, h⟩)))
      rw [Finset.sum_eq_single_of_mem β hβ fun δ hδ kernel_nonzero => if_neg fun h =>
        kernel_nonzero (hap _ hδ _ hβ (germ_transitive h (germ_symmetric hg))), if_pos hg]
    · rw [Finset.sum_eq_zero fun β _ => if_neg fun hg => h hg.2.1]
      exact (hD L _ (S.X γ.1) γ.2).2.1 (by_contra fun h' => h (hT.inf γ h'))

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
