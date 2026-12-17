module
public import Proofs.transcendental_valuation_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_ring_transcendental_bounds

theorem lift_implies_property_main : lift_implies_main_theorem_statement := by
  intro hV G G' hL F K _ _ _ _ P t y D g H hM hD hP h_height_bound_15
  obtain ⟨hG, hGG'⟩ := hL
  have mono : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi =>
    ((growth_hierarchy_axioms_holds G hG).2.2.2.1 i 99 g g hi le_rfl).trans (hGG' g)
  have monomial_from_finsupp : ∀ i, i ≤ 99 → (G^[i] g : ℝ) ≤ G' g := fun i hi => by exact_mod_cast mono i hi
  have hH : 0 ≤ H := (coeff_height_le_bound P 0 0).1.trans h_height_bound_15
  refine ⟨(encard_bound_for_valuations_not_closed_under_derivation hV hG hM hP hD).trans (by exact_mod_cast mono 6 (by norm_num)), ?_⟩
  intro a b ha hb
  refine ⟨fun f hf => ?_, fun ha0 => ?_, fun algebra_map_prod => ?_⟩
  · rcases hf with rfl | rfl | rfl | rfl
    · exact condition_monotone_in_parameters (is_difference_add hG hH ha hb) ((mono 1 (by norm_num)))
        (by gcongr; simpa using mono 1 (by norm_num))
    · exact condition_monotone_in_parameters (pred_comp_real_scalar_mul hG hH ha hb) ((mono 1 (by norm_num)))
        (by gcongr; simpa using mono 1 (by norm_num))
    · exact condition_monotone_in_parameters (approximation_inverse_bound hG hM hP h_height_bound_15 ha) (mono 4 (by norm_num))
        (by gcongr; simpa using mono 4 (by norm_num))
    · exact condition_monotone_in_parameters (derivation_valuation_bound_valuation_ring_transcendental_bounds hG hM hP h_height_bound_15 hD ha) (mono 12 (by norm_num))
        (by gcongr; simpa using mono 12 (by norm_num))
  · refine (Set.encard_le_encard fun O hO => ?_).trans
      ((encard_bound_for_valuations_with_height_condition hV hG hM hP h_height_bound_15 ha ha0).trans (by exact_mod_cast mono 6 (by norm_num)))
    rcases hO with hO | hO
    · exact Or.inl hO
    · refine Or.inr (lt_of_le_of_lt ?_ hO)
      have : 0 ≤ 1 + H + ht (valuation_apply_x O t) + ht (valuation_apply_x O y) := by
        have := ht_nonneg_heights_valuations_kahler_3 (valuation_apply_x O t); have := ht_nonneg_heights_valuations_kahler_3 (valuation_apply_x O y); linarith
      exact mul_le_mul_of_nonneg_right (monomial_from_finsupp 6 (by norm_num)) this
  · refine (Set.encard_le_encard fun O hO => ?_).trans
      ((encard_bound_for_ordering_split hV hG hM hP h_height_bound_15 ha hb algebra_map_prod).trans (by exact_mod_cast mono 20 (by norm_num)))
    simp only [Set.mem_ofPred_eq] at hO ⊢
    refine lt_of_le_of_lt ?_ hO
    have : 0 ≤ 1 + H + ht (valuation_apply_x O a) := by have := ht_nonneg_heights_valuations_kahler_3 (valuation_apply_x O a); linarith
    exact mul_le_mul_of_nonneg_right (monomial_from_finsupp 20 (by norm_num)) this

end valuation_height_bounds_4.heights_valuations_kahler
