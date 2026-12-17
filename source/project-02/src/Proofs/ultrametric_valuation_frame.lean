import Proofs.valuation_extension_2
import Proofs.valuation_order_reduction
import Proofs.valuation_ring_hom_props_3
import Proofs.frame_derivative_root
import Proofs.valuation_finitary_sum_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem main_prop_structure.local_existence_main (k : main_prop_structure) (h : transcendental_extension_setup L t) : integral_valuation_structure L t := k.combined_axioms.mean L Ω t h

theorem main_prop_structure.implies_scheme_height_bounds_3 (k : main_prop_structure) (h : transcendental_extension_setup L t) (b : ring_hom_data L t) : rank_one_valuation_extension L b.1 := k.valuation_residue_field_2 L Ω t h b

theorem main_prop_structure.product_ball (k : main_prop_structure) (h : transcendental_extension_setup L t) (b : ring_hom_data L t) : gauss_valuation_axioms L b.1 := k.gauss_norm_exists_2 L Ω b.1 (k.implies_scheme_height_bounds_3 h b)

theorem main_prop_structure.nonempty_scheme_height_bounds (k : main_prop_structure) (h : transcendental_extension_setup L t) : Nonempty (ring_hom_data L t) := by
  obtain ⟨hc, π, hπ, -⟩ := (k.local_existence_main h).nonempty_extension_existence_valuation_ideal_multiplicative_properties ⟨⊥, inferInstance⟩
  obtain ⟨P⟩ := (@k.def_X.infinitely_many_valuations_2 L _ _ _ _ hc).nonempty
  exact ⟨(hπ P).choose⟩

theorem main_prop_structure.nonempty_frame (k : main_prop_structure) [h : alg_closed_char_zero_with_transcendental_ext Ω F] : Nonempty (Frame Ω F) := by
  obtain ⟨x, hx, -⟩ := h.finite_type_integral_finitely_generated
  obtain ⟨D, hD⟩ := k.def_X.exists_derivation_unit Ω F x fun c hc => hx (hc ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

theorem main_prop_structure.to_fiber_data (k : main_prop_structure) [alg_closed_char_zero_with_transcendental_ext Ω F] (h : transcendental_extension_setup L t) {b : ring_hom_data L t} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S}
    (hM : good_model b.1 M) : M.tovaluation_reduction_data_reduced_basis_valuation.main_prop_structure b.1 :=
  k.bounded_module_condition L Ω F b.1 S M.tovaluation_reduction_data_reduced_basis_valuation (k.implies_scheme_height_bounds_3 h b) hM.tocompatible_valuation_axioms

theorem main_prop_structure.int_valuation (k : main_prop_structure) [alg_closed_char_zero_with_transcendental_ext Ω F] (h : transcendental_extension_setup L t) (X : Frame Ω F) {b : ring_hom_data L t} {S : galois_frame_structure L}
    {M : reduction_problem_data Ω F S} (hM : good_model b.1 M) : full_reduction_structure_axioms X b.1 M :=
  k.loc.fill L Ω F t h X b S M hM

theorem main_prop_structure.ratio_mod_p (k : main_prop_structure) [alg_closed_char_zero_with_transcendental_ext Ω F] (h : transcendental_extension_setup L t) {b : ring_hom_data L t} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S}
    (hM : good_model b.1 M) (β : S.dependent_pair_type) {a : F} (ha : a ≠ 0) : ∑ᶠ (x) (_ : M.Over x β), x.to_fin_conversion a =
      M.lift_to_pair_construction Ω β a + if β ∈ S.count_in_N then M.lift_to_pair_construction Ω (S.H_dominates_image β) a else 0 := by
  obtain ⟨c, hc⟩ := (k.to_fiber_data h hM).scale β.1 a ha
  obtain ⟨c', hc'⟩ := (k.to_fiber_data h hM).scale (S.H_dominates_image β).1 a ha
  rw [hM.slope β a c c' hc hc', (k.to_fiber_data h hM).eq_adjoined_ideal_of_homogeneous_agreement β a c hc, (k.to_fiber_data h hM).eq_adjoined_ideal_of_homogeneous_agreement _ a c' hc']

theorem top_is_representable (b : Valuation Ω ℝ≥0) : adjoin_simple_condition b (⊤ : ValuationSubring F) := fun _ _ => trivial

theorem tendsto_cubic_bound.mono {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} {Φ Φ' : Finset F} (h : tendsto_cubic_bound M Φ') (hΦ : Φ ⊆ Φ') : tendsto_cubic_bound M Φ :=
  fun u hu => h u (hΦ hu)

theorem constant_one_is_cocycle (k : main_prop_structure) [alg_closed_char_zero_with_transcendental_ext Ω F] {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) : gauss_valuation_nondegeneracy M fun _ => 1 := by
  have h : ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, x.to_fin_conversion (1 : F) = 0 := fun x => by simpa using k.def_X.trivial_on_base Ω F x 1 one_ne_zero
  refine ⟨fun _ => one_ne_zero, fun β => ⟨fun x _ => Or.inr ?_, ?_, ?_⟩, fun _ _ _ => rfl, ?_⟩ <;> simp [h]

end bounded_height_framework.scheme_height_bounds
