import Proofs.schmidt_frame_properties
import Proofs.frame_weight_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem approximation_implies_step_approximation_main_conjecture_and_valuation_frame : implication_approximation_to_step := by
  intro sp ch deg_lex_monomial_order k K _ _ _ _ z g n₀ n₁ hz hg h2 h₀ h₁
  obtain ⟨j, l, l', X, s, b, hx, hb, hex, kernel_nonzero⟩ := ch k K z hz
  have key (w : ℕ) : ∃ (e : Fin (dim g w) → K) (J : Fin (dim g w) → ℕ × ℕ × ℕ) (N : ℕ), 2 ≤ w → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X w e ∧
      (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧ ∀ i j, weighted_step_sum X z (J j) (e i) = if i = j then 1 else 0 := by
    by_cases hw : 2 ≤ w
    swap
    · exact ⟨0, 0, 0, fun h => absurd h hw⟩
    obtain ⟨f, hf⟩ := (exists_power_basis sp X (hg X) h2).2 w hw
    obtain ⟨m1, double_poly_map⟩ := deg_lex_monomial_order k K X s b hb z w _ f hf
    obtain ⟨J, h3, h4⟩ := m1 hz
    obtain ⟨⟨e, h5, reduction_coordinate_height_dichotomy⟩, -⟩ := double_poly_map J h3 h4
    refine ⟨e, J, Finset.univ.sup fun j => (J j).1 + (J j).2.1 + (J j).2.2, fun _ => ⟨h5, fun j => ⟨?_, h3 j⟩, reduction_coordinate_height_dichotomy⟩⟩
    have := Finset.le_sup (f := fun j => (J j).1 + (J j).2.1 + (J j).2.2) (Finset.mem_univ j)
    exact ⟨le_trans (by omega) this, le_trans (by omega) this, le_trans (by omega) this⟩
  choose e J N he using key
  refine ⟨l + l' + (s * (2 * n₀ + n₁ + 1) * degree_2 X + s + degree_2 X) + (weight_set n₀ n₁).sup N, _, X, s, b, e, hex,
    ⟨h2, h₀, h₁⟩, hg X, ⟨j, l, l', by omega, by omega, hx⟩, hb, kernel_nonzero, ⟨le_rfl, by omega⟩, fun w hw => ?_⟩
  obtain ⟨a1, a2, a3⟩ := he w (weight_in_range_bounds h₀ h₁ hw).1
  have := (Finset.le_sup (f := N) hw).trans (Nat.le_add_left _ (l + l' + (s * (2 * n₀ + n₁ + 1) * degree_2 X + s + degree_2 X)))
  exact ⟨a1, J w, fun j => ⟨(a2 j).1.trans ⟨this, this, this⟩, (a2 j).2⟩, a3⟩

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
