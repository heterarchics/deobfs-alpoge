import Proofs.valuation_reduction_props_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem master_properties_imply_boundedness_under_galois : master_bundle_implies_galois_boundedness := by
  intro cartan_element_bracket_action S K _ A z ν ω ⟨m1, double_poly_map, implication_chain_7, galois_division_valuation, transfer_integral_closure, galois_analytic_div, stabilizer_axioms⟩ hω
  have al := cartan_element_bracket_action.alg K A
  have deg_lex_monomial_order := cartan_element_bracket_action.mon K A
  have a0 : polynomial_data_structure A fun _ => 0 := by simpa using al.nat 0
  have a1 : polynomial_data_structure A fun _ => 1 := by simpa using al.nat 1
  have h1 (i t) : polynomial_data_structure A fun τ => (z.map τ.φ).eval_term ν i t := by
    rcases t with t | t | t
    · exact al.mul _ _ (al.sub _ _ (al.mul _ _ (al.atom _ (implication_chain_7 _ _).1) (al.atom _ (implication_chain_7 _ _).2))
        (al.mul _ _ (al.atom _ (implication_chain_7 _ _).1) (al.atom _ (implication_chain_7 _ _).2))) (al.atom _ (galois_division_valuation _ _))
    · simp only [coefficient_bundle.eval_term, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (double_poly_map _ _)) (al.atom _ (transfer_integral_closure _ _)), a0]
    · exact al.mul _ _ (al.atom _ m1) (al.atom _ (galois_analytic_div _ _))
  have h2 (i t) : polynomial_data_structure A fun τ => (z.map τ.φ).vanishing_step ν i t := by
    rcases t with t | t
    · simp only [coefficient_bundle.vanishing_step, Matrix.of_apply, Sum.elim_inl]
      split_ifs
      exacts [a1, a0]
    · refine al.det _ _ fun j l => ?_
      simp only [Matrix.updateCol_apply]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (double_poly_map _ _)) (al.atom _ (transfer_integral_closure _ _)), h1 _ _]
  have h3 (t) : grid_index_type A fun τ => (z.map τ.φ).weight_function_coefficient_bundle_construction_2 τ.v ν t := by
    rcases t with t | t
    exacts [deg_lex_monomial_order.one, deg_lex_monomial_order.inv _ (cartan_element_bracket_action.mat K _ A _ _ (fun _ => 1) h1 fun _ => deg_lex_monomial_order.one).1]
  have h4 {r} (M : Matrix (Fin r) (Fin S.M) K) (h : ∀ i j, M i j ∈ (A : Set K)) (w) :
      grid_index_type A fun τ => height_bound_valuation_norm_height_bounds τ.v (M.map τ.φ) (ω τ w) :=
    (cartan_element_bracket_action.mat K _ A _ (fun τ => M.map τ.φ) (fun τ => ω τ w) (fun i j => al.atom _ (h i j)) (hω w)).2.1
  exact ⟨(cartan_element_bracket_action.trop K A).log _ (deg_lex_monomial_order.max _ _ deg_lex_monomial_order.one (deg_lex_monomial_order.sup _ _ fun a =>
      (cartan_element_bracket_action.mat K _ A _ _ _ h2 h3).2.2 (fun τ => (z.map τ.φ).p a) fun i => al.atom _ (stabilizer_axioms a i))),
    (cartan_element_bracket_action.trop K A).log _ (deg_lex_monomial_order.mul _ _ (deg_lex_monomial_order.mul _ _ (deg_lex_monomial_order.mul _ _ (deg_lex_monomial_order.mul _ _ (h4 _ double_poly_map _) (h4 _ (fun i j => (implication_chain_7 i j).1) _))
      (h4 _ galois_division_valuation _)) (h4 _ transfer_integral_closure _)) (h4 _ galois_analytic_div _))⟩

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
