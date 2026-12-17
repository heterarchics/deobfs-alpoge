module
public import Proofs.transcendence_basis_pair
public import Proofs.transcendence_wronskian

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

theorem ratios_adjoin_full (P : Pair) (b : Fin (P.M + 1)) :
    IntermediateField.adjoin ℚ (Set.range fun i => P.x i / P.x b) = ⊤ := by
  refine eq_top_iff.2 (P.adjoin_eq_top_4 ▸ IntermediateField.adjoin_le_iff.2 ?_)
  rintro _ ⟨i, rfl⟩
  have hxi : P.x i = (P.x i / P.x b) / (P.x 0 / P.x b) := by
    rw [P.x_zero]; field_simp [P.x_ne b]
  rw [hxi]
  exact div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    (IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩)

theorem valuation_one_elements_exist (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hb : ∀ i, P.x i / P.x b ∈ O) : ∃ (S : Fin P.n → Fin (P.M + 1)) (e : Fin P.n → Bool),
      P.determinant_ratio (fun l => if e l then 1 + P.x (S l) / P.x b else P.x (S l) / P.x b) ≠ 0 ∧
        ∀ l, O.valuation (if e l then 1 + P.x (S l) / P.x b else P.x (S l) / P.x b) = 1 := by
  set y : Fin (P.M + 1) → P.K := fun i => P.x i / P.x b with hy
  obtain ⟨S, hS⟩ := transcendence_basis_exists_for_pair P y (ratios_adjoin_full P b)
  set w : Fin P.n → P.K := fun l => P.x (S l) / P.x b with hw
  have hw0 : ∀ l, w l ≠ 0 := fun l => div_ne_zero (P.x_ne _) (P.x_ne b)
  have h_bound_49 : ∀ l, O.valuation (w l) ≤ 1 := fun l => (O.valuation_le_one_iff _).2 (hb _)
  refine ⟨S, fun l => decide (O.valuation (w l) ≠ 1), ?_, ?_⟩
  · set v : Fin P.n → P.K := fun l =>
      if decide (O.valuation (w l) ≠ 1) then 1 + P.x (S l) / P.x b else P.x (S l) / P.x b with boolean_component_weight
    have cons_le_sum_pairs : ∀ l, v l ≠ 0 := by
      intro l
      simp only [boolean_component_weight]
      split_ifs with h
      · intro h0
        have h1 := Valuation.map_one_add_of_lt O.valuation
          (lt_of_le_of_ne (h_bound_49 l) (of_decide_eq_true h))
        rw [h0, map_zero] at h1
        exact zero_ne_one h1
      · exact hw0 l
    have homogeneous_poly_deriv_at_zero : ∀ l j, P.shift_deriv j (v l) = P.shift_deriv j (w l) := by
      intro l j
      simp only [boolean_component_weight, hw]
      split_ifs
      · rw [map_add, Derivation.map_one_eq_zero, zero_add]
      · rfl
    have h_matrix_def_2 : (Matrix.of fun i j => P.shift_deriv j (v i) / v i) =
        Matrix.diagonal (fun l => w l / v l) * Matrix.of fun i j => P.shift_deriv j (w i) / w i := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, homogeneous_poly_deriv_at_zero]
      field_simp [cons_le_sum_pairs i, hw0 i]
    have nonvanishing_log_representation : P.determinant_ratio v = (∏ l, w l / v l) * P.determinant_ratio w := by
      simp only [Pair.determinant_ratio]
      rw [h_matrix_def_2, Matrix.det_mul, Matrix.det_diagonal]
    rw [nonvanishing_log_representation]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l _ => div_ne_zero (hw0 l) (cons_le_sum_pairs l))
      (transcendence_basis_pair_nonzero P hS)
  · intro l
    by_cases h : O.valuation (w l) = 1
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
      exact h
    · simp only [h, ne_eq, not_false_eq_true, decide_true, ite_true]
      exact Valuation.map_one_add_of_lt O.valuation (lt_of_le_of_ne (h_bound_49 l) h)

end bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
