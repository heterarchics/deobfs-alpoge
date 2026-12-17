module

public import Proofs.quadratic_field_height_bounds_4

@[expose] public section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open valuation_height_bounds_3.collinear_cospherical_decomposition

variable {S T : Set (EuclideanSpace ℝ (Fin 2))}

private lemma encard_subset_extension {k : ℕ∞} (hTS : T ⊆ S) (h : k < T.encard) :
    ∃ U ⊆ S, U ⊆ T ∧ U.encard = k + 1 := by
  obtain ⟨U, hUT, hU⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt h)
  exact ⟨U, hUT.trans hTS, hUT, hU⟩

private lemma collinear_subset_encard_le_two (hTS : T ⊆ S)
    (has_deriv_at_smul_single : ∀ U ⊆ S, U.encard = 3 → ¬ Collinear ℝ U) (hT : Collinear ℝ T) : T.encard ≤ 2 := by
  by_contra! h
  obtain ⟨U, hUS, hUT, hU⟩ := encard_subset_extension hTS h
  exact has_deriv_at_smul_single U hUS hU (hT.subset hUT)

private lemma cospherical_subset_encard_le_three (hTS : T ⊆ S)
    (h_deriv_bound_4 : ∀ U ⊆ S, U.encard = 4 → ¬ EuclideanGeometry.Cospherical U)
    (hT : EuclideanGeometry.Cospherical T) : T.encard ≤ 3 := by
  by_contra! h
  obtain ⟨U, hUS, hUT, hU⟩ := encard_subset_extension hTS h
  exact h_deriv_bound_4 U hUS hU (hT.subset hUT)

theorem plane_point_bound_implication_quadratic_field_height_bounds_3 : numeric_bound_implication := by
  intro N hN S hS has_deriv_at_smul_single h_deriv_bound_4
  rcases le_or_gt S.encard N with h | h
  · exact h.trans (by exact_mod_cast Nat.le_add_right N 7)
  obtain ⟨T, hTS, hdiff, hT⟩ := hN S hS h
  have implies_chain_step : T.encard ≤ 3 := hT.elim
    (fun hc ↦ (collinear_subset_encard_le_two hTS has_deriv_at_smul_single hc).trans (by norm_num))
    (cospherical_subset_encard_le_three hTS h_deriv_bound_4)
  calc S.encard = (S \ T).encard + T.encard := (Set.encard_sdiff_add_encard_of_subset hTS).symm
    _ ≤ 4 + 3 := add_le_add hdiff implies_chain_step
    _ = (7 : ℕ) := by norm_num
    _ ≤ (N + 7 : ℕ) := by exact_mod_cast Nat.le_add_left 7 N

end valuation_height_bounds_3.quadratic_field_height_bounds
