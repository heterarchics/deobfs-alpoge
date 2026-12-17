import Proofs.valuation_reduction_props_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem prop_a1_main_theorem : prop_a1_main_conjecture_and_valuation_frame := by
  intro cartan_element_bracket_action ce K _ A
  have al := cartan_element_bracket_action.alg K A
  have deg_lex_monomial_order := cartan_element_bracket_action.mon K A
  have tr := cartan_element_bracket_action.trop K A
  have h1 (s M w : ℕ) (b : Fin s → K) (ξ : Fin M → K) (hb : ∀ i, b i ∈ A) (hξ : ∀ j, ξ j ∈ A) (j) :
      grid_index_type A fun τ => wt τ.v (fun i => τ.φ (b i)) (fun j => τ.φ (ξ j)) w j :=
    deg_lex_monomial_order.pow _ w (deg_lex_monomial_order.inf _ _ fun l => deg_lex_monomial_order.atom _ (al.sub _ _ (al.atom _ (hξ j)) (al.atom _ (hb l))))
  refine ⟨h1, fun S z ⟨m1, double_poly_map, implication_chain_7, galois_division_valuation, transfer_integral_closure, galois_analytic_div, stabilizer_axioms, chart_existence⟩ => ?_⟩
  have sub (f g) (hf : is_log_ratio_of_suprema A f) (hg : is_log_ratio_of_suprema A g) : is_log_ratio_of_suprema A fun τ => f τ - g τ := by
    simpa [sub_eq_add_neg] using tr.add _ _ hf (tr.neg _ hg)
  have mul (f) (c : ℝ) (n : ℤ) (h : c = n) (hf : is_log_ratio_of_suprema A f) : is_log_ratio_of_suprema A fun τ => c * f τ := h ▸ tr.int f n hf
  have h2 (n) : is_log_ratio_of_suprema A fun τ => sup_det_log_bound τ.v (z.map τ.φ).b (z.map τ.φ).u n :=
    tr.log _ (deg_lex_monomial_order.sup _ _ fun q => deg_lex_monomial_order.sup _ _ fun σ => deg_lex_monomial_order.atom _ (al.det _ _ fun i j => al.div _ _
      (al.sub _ _ (al.atom _ (double_poly_map _ _)) (al.atom _ (double_poly_map _ _))) (al.sub _ _ (al.atom _ (m1 _)) (al.atom _ (m1 _)))))
  have h3 (ν) : is_log_ratio_of_suprema A fun τ => (z.map τ.φ).pair_index_to_nat τ.v ν := by
    obtain ⟨c1, c2⟩ := ce S K A (z.c ν) ν (fun τ => wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ) (chart_existence ν)
      fun w j => h1 _ _ w _ _ m1 implication_chain_7 j
    exact tr.add _ _ (tr.add _ _ (mul _ _ (2 * S.g - 2) (by simp) (sub _ _ (tr.add _ _ c1 (h2 _)) (h2 _)))
      (mul _ _ (3 * (ν : ℕ)) (by simp) (tr.max _ _ tr.zero (tr.neg _ (tr.log _ (deg_lex_monomial_order.atom _ (al.atom _ (chart_existence ν).1)))))))
      (mul _ _ S.A (by simp) c2)
  have h4 : is_log_ratio_of_suprema A fun τ => (z.map τ.φ).threshold_power τ.v :=
    tr.min _ _ (mul _ _ (2 * S.g - 2) (by simp) (h2 _)) (tr.inf _ _ h3)
  exact ⟨h4, sub _ _ (tr.add _ _ (mul _ _ (S.m.choose 2) (by simp [Nat.cast_choose_two]) h4)
    (tr.log _ (cartan_element_bracket_action.mat K _ A _ (fun τ => z.V.map τ.φ) _ (fun i j => al.atom _ (galois_analytic_div i j)) (h1 _ _ _ _ _ m1 galois_division_valuation)).1))
    (tr.log _ (cartan_element_bracket_action.mat K _ A _ (fun τ => z.V₁.map τ.φ) _ (fun i j => al.atom _ (stabilizer_axioms i j)) (h1 _ _ _ _ _ m1 transfer_integral_closure)).1)⟩

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
