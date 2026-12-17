import Proofs.transcendence_hypotheses_bundle

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds.binary_tree (top_determinant_sup height_bound_valuation_norm_height_bounds column_update_ratio top)

namespace definability_matrix_transfer

variable {P : Type} [has_nat_size P] {V : P → Type}

theorem definite_description_piecewise (al : measurable_function_class) {f g : ∀ π (τ : valuation_data_valuation_norm_height_bounds (V π)), τ.k} (p : P → Prop) [∀ π, Decidable (p π)]
    (hf : polynomial_data_structure V f) (hg : polynomial_data_structure V g) : polynomial_data_structure V fun π τ => if p π then f π τ else g π τ := by
  refine al.cases p ?_ ?_
  · convert al.pull (ρ := fun π : {π // p π} => π.1) hf admissible_growth.id'.val using 2 with π
    exact funext fun τ => if_pos π.2
  · convert al.pull (ρ := fun π : {π // ¬p π} => π.1) hg admissible_growth.id'.val using 2 with π
    exact funext fun τ => if_neg π.2

theorem update_col_preserves_definability (al : measurable_function_class) {r : P → ℕ} (M : ∀ π (τ : valuation_data_valuation_norm_height_bounds (V π)), Matrix (Fin (r π)) (Fin (r π)) τ.k)
    (p : ∀ π (τ : valuation_data_valuation_norm_height_bounds (V π)), Fin (r π) → τ.k) (c i j : ∀ π, Fin (r π))
    (hM : polynomial_data_structure V fun π τ => M π τ (i π) (j π)) (hp : polynomial_data_structure V fun π τ => p π τ (i π)) :
    polynomial_data_structure V fun π τ => (M π τ).updateCol (c π) (p π τ) (i π) (j π) := by
  simp only [Matrix.updateCol_apply]
  exact definite_description_piecewise al _ hp hM

theorem update_row_preserves_definability (al : measurable_function_class) {r : P → ℕ} (M : ∀ π (τ : valuation_data_valuation_norm_height_bounds (V π)), Matrix (Fin (r π)) (Fin (r π)) τ.k)
    (p : ∀ π (τ : valuation_data_valuation_norm_height_bounds (V π)), Fin (r π) → τ.k) (c i j : ∀ π, Fin (r π))
    (hM : polynomial_data_structure V fun π τ => M π τ (i π) (j π)) (hp : polynomial_data_structure V fun π τ => p π τ (j π)) :
    polynomial_data_structure V fun π τ => (M π τ).updateRow (c π) (p π τ) (i π) (j π) := by
  simp only [Matrix.updateRow_apply]
  exact definite_description_piecewise al _ hp hM

theorem matrix_norm_valuation_transfer_definability_matrix_transfer (al : measurable_function_class) (deg_lex_monomial_order : ratio_suprema_closure) : matrix_weighted_sum_identity := by
  intro P _ V J r A ω hr left_kernel_of_one_minus_eps hA hω
  have h1 : grid_index_type V fun π τ => top_determinant_sup τ.v (A π τ) (ω π τ) :=
    (deg_lex_monomial_order.many (I := fun π => Fin (r π) → J π)
      (f := fun π τ σ => τ.v ((A π τ).submatrix id σ).det * ∏ j, ω π τ (σ j)) ((uniform_measure_bound.fin hr).measurable_fun_imp left_kernel_of_one_minus_eps)
      fun _ _ ρ hρ σ => deg_lex_monomial_order.mul
        (deg_lex_monomial_order.atom (al.det (M := fun π τ => (A (ρ π) τ).submatrix id (σ π)) (hr.comp hρ) fun _ _ ρ' h_one_le_rho j =>
          hA _ (fun π => ρ (ρ' π)) (hρ.comp h_one_le_rho) fun π => ((j π).1, σ (ρ' π) (j π).2)))
        ((deg_lex_monomial_order.many (f := fun π τ j => ω (ρ π) τ (σ π j)) (uniform_measure_bound.fin (hr.comp hρ)) fun _ _ ρ' h_one_le_rho j =>
          hω _ (fun π => ρ (ρ' π)) (hρ.comp h_one_le_rho) fun π => σ (ρ' π) (j π)).2.2 fun _ => Finset.univ)).1
  have h2 : grid_index_type V fun π τ => top τ.v (A π τ) (ω π τ) :=
    (deg_lex_monomial_order.many (I := fun π => Fin (r π) × J π) (f := fun π τ q => τ.v (A π τ q.1 q.2) * ω π τ q.2)
      ((uniform_measure_bound.fin hr).finprod_2 left_kernel_of_one_minus_eps) fun _ _ ρ hρ q => deg_lex_monomial_order.mul (deg_lex_monomial_order.atom (hA _ ρ hρ q)) (hω _ ρ hρ fun π => (q π).2)).1
  refine ⟨h1, deg_lex_monomial_order.mul (deg_lex_monomial_order.pow (deg_lex_monomial_order.max deg_lex_monomial_order.one h2) hr) (deg_lex_monomial_order.max deg_lex_monomial_order.one (deg_lex_monomial_order.inv h1)), fun p hp => ?_⟩
  simp only [column_update_ratio, div_eq_mul_inv]
  exact deg_lex_monomial_order.mul (deg_lex_monomial_order.many (I := fun π => (Fin (r π) → J π) × Fin (r π))
      (f := fun π τ x => τ.v (((A π τ).submatrix id x.1).updateCol x.2 (p π τ)).det *
        ∏ j ∈ Finset.univ.erase x.2, ω π τ (x.1 j)) (((uniform_measure_bound.fin hr).measurable_fun_imp left_kernel_of_one_minus_eps).finprod_2 (uniform_measure_bound.fin hr))
      fun _ _ ρ hρ x => deg_lex_monomial_order.mul
        (deg_lex_monomial_order.atom (al.det (M := fun π τ => ((A (ρ π) τ).submatrix id (x π).1).updateCol (x π).2 (p (ρ π) τ))
          (hr.comp hρ) fun _ _ ρ' h_one_le_rho j => update_col_preserves_definability al
            (fun π τ => (A (ρ (ρ' π)) τ).submatrix id (x (ρ' π)).1) (fun π τ => p (ρ (ρ' π)) τ) _ _ _
            (hA _ (fun π => ρ (ρ' π)) (hρ.comp h_one_le_rho) fun π => ((j π).1, (x (ρ' π)).1 (j π).2))
            (al.pull hp.2 ((hρ.comp h_one_le_rho).sigma_mk fun π => (j π).1))))
        ((deg_lex_monomial_order.many (f := fun π τ j => ω (ρ π) τ ((x π).1 j)) (uniform_measure_bound.fin (hr.comp hρ)) fun _ _ ρ' h_one_le_rho j =>
          hω _ (fun π => ρ (ρ' π)) (hρ.comp h_one_le_rho) fun π => (x (ρ' π)).1 (j π)).2.2
            fun π => Finset.univ.erase (x π).2)).1 (deg_lex_monomial_order.inv h1)

theorem basis_vector_weighted_sum_property_definability_matrix_transfer (al : measurable_function_class) (deg_lex_monomial_order : ratio_suprema_closure) : basis_vector_weighted_sum_property_transcendence_main_implications := fun _ _ _ _ _ _ b ξ j hs hw =>
  deg_lex_monomial_order.pow (deg_lex_monomial_order.many (f := fun π τ l => τ.v (τ.φ (ξ π (j π)) - τ.φ (b π l))) (uniform_measure_bound.fin hs) fun _ _ ρ _ l =>
    deg_lex_monomial_order.atom (al.sub (al.atom fun π => ξ (ρ π) (j (ρ π))) (al.atom fun π => b (ρ π) (l π)))).2.1 hw

end definability_matrix_transfer

theorem statement_d_implies_f_implies_h_unconditional : matrix_norm_and_weighted_sum_from_valuations := fun al deg_lex_monomial_order => ⟨definability_matrix_transfer.matrix_norm_valuation_transfer_definability_matrix_transfer al deg_lex_monomial_order, definability_matrix_transfer.basis_vector_weighted_sum_property_definability_matrix_transfer al deg_lex_monomial_order⟩

end bounded_height_framework.algebraic_independence_bounding
