import Proofs.definability_matrix_transfer

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure scheme_height_bounds.main_arithmetic_geometry_results.pairing_pattern_structure definability_matrix_transfer
open scheme_height_bounds.binary_tree (top_determinant_sup)

namespace matrix_family_preservation

variable {P : Type} [has_nat_size P] {V : P → Type} (al : measurable_function_class) (deg_lex_monomial_order : ratio_suprema_closure) (mm : matrix_weighted_sum_identity) (equiv_gamma_in_lie_algebra : basis_vector_weighted_sum_property_transcendence_main_implications)
  {g r s M : P → ℕ}

theorem dim_of_bounded_functions (hg : admissible_growth g) (w : ℕ) : admissible_growth fun π => dim (g π) w := (admissible_growth.const _).mul hg.sub_2

theorem matrix_dim_is_multiplicative (hr : admissible_growth r) (hM : admissible_growth M) : uniform_measure_bound fun π => eventually_in_submodule (r π) (M π) :=
  ((uniform_measure_bound.fin hr).measurable_fun_imp (uniform_measure_bound.fin hM)).finprod_2 (uniform_measure_bound.fin hr)

include al

theorem matrix_equivalence_preservation (hr : admissible_growth r) (A A' : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π)) (x : ∀ π, eventually_in_submodule (r π) (M π))
    (j : ∀ π, Fin (M π)) : polynomial_data_structure V fun π τ => submatrix_update_col_det ((A π).map τ.φ) ((A' π).map τ.φ) (x π) (j π) :=
  al.det (M := fun π τ => (((A π).map τ.φ).submatrix id (x π).1).updateCol (x π).2 fun l => (A' π).map τ.φ l (j π))
    hr fun _ _ ρ _ i => update_col_preserves_definability al (fun π τ => ((A (ρ π)).map τ.φ).submatrix id (x (ρ π)).1)
      (fun π τ l => (A' (ρ π)).map τ.φ l (j (ρ π))) _ _ _
      (al.atom fun π => A (ρ π) (i π).1 ((x (ρ π)).1 (i π).2)) (al.atom fun π => A' (ρ π) (i π).1 (j (ρ π)))

theorem row_extraction_preservation (hg : admissible_growth g) (z : ∀ π, matrix_system_data (V π) (g π) (s π) (M π)) (t : ∀ π, derivation_on_polynomial_ring (g π) (M π))
    (j : ∀ π, Fin (M π)) : polynomial_data_structure V fun π τ => ((z π).map τ.φ).row (t π) (j π) :=
  have h := dim_of_bounded_functions hg
  al.mul (al.sub
    (al.mul (matrix_equivalence_preservation al (h 7) (fun π => (z π).B) (fun π => (z π).B) (fun π => (t π).1) j)
      (matrix_equivalence_preservation al (h 7) (fun π => (z π).B) (fun π => (z π).B') (fun π => (t π).2.1) j))
    (al.mul (matrix_equivalence_preservation al (h 7) (fun π => (z π).B) (fun π => (z π).B) (fun π => (t π).2.1) j)
      (matrix_equivalence_preservation al (h 7) (fun π => (z π).B) (fun π => (z π).B') (fun π => (t π).1) j)))
    (matrix_equivalence_preservation al (h 17) (fun π => (z π).C) (fun π => (z π).C) (fun π => (t π).2.2) j)

include deg_lex_monomial_order equiv_gamma_in_lie_algebra

theorem matrix_column_operation_preservation_matrix_family_preservation (hr : admissible_growth r) (hs : admissible_growth s) (hM : admissible_growth M) (A : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π))
    (b : ∀ π, Fin (s π) → V π) (ξ : ∀ π, Fin (M π) → V π) (w : ℕ) (x : ∀ π, eventually_in_submodule (r π) (M π)) :
    grid_index_type V fun π τ => inverse_weighted_sup τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) w) (x π) :=
  deg_lex_monomial_order.inv (deg_lex_monomial_order.many (f := fun π τ j => τ.v (submatrix_update_col_det ((A π).map τ.φ) ((A π).map τ.φ) (x π) j) *
    wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) w j) (uniform_measure_bound.fin hM) fun _ _ ρ hρ j => deg_lex_monomial_order.mul
      (deg_lex_monomial_order.atom (matrix_equivalence_preservation al (hr.comp hρ) (fun π => A (ρ π)) (fun π => A (ρ π)) (fun π => x (ρ π)) j))
      (equiv_gamma_in_lie_algebra _ _ _ _ (fun _ => w) (fun π => b (ρ π)) (fun π => ξ (ρ π)) j (hs.comp hρ) (.const w))).1

theorem specific_row_preservation (hg : admissible_growth g) (hs : admissible_growth s) (hM : admissible_growth M) (z : ∀ π, matrix_system_data (V π) (g π) (s π) (M π))
    (t : ∀ π, derivation_on_polynomial_ring (g π) (M π)) : grid_index_type V fun π τ => ((z π).map τ.φ).log_base_ratio τ.v (t π) :=
  have h := dim_of_bounded_functions hg
  deg_lex_monomial_order.mul (deg_lex_monomial_order.mul
    (matrix_column_operation_preservation_matrix_family_preservation al deg_lex_monomial_order equiv_gamma_in_lie_algebra (h 7) hs hM (fun π => (z π).B) (fun π => (z π).b) (fun π => (z π).ξ) 7 fun π => (t π).1)
    (matrix_column_operation_preservation_matrix_family_preservation al deg_lex_monomial_order equiv_gamma_in_lie_algebra (h 7) hs hM (fun π => (z π).B) (fun π => (z π).b) (fun π => (z π).ξ) 7 fun π => (t π).2.1))
    (matrix_column_operation_preservation_matrix_family_preservation al deg_lex_monomial_order equiv_gamma_in_lie_algebra (h 17) hs hM (fun π => (z π).C) (fun π => (z π).b) (fun π => (z π).ξ) 17 fun π => (t π).2.2)

include mm

omit al deg_lex_monomial_order in
theorem matrix_entrywise_preservation (hr : admissible_growth r) (hs : admissible_growth s) (hM : admissible_growth M) (z : ∀ π, matrix_system_data (V π) (g π) (s π) (M π)) (w : ℕ)
    (A : ∀ π (τ : valuation_data_valuation_norm_height_bounds (V π)), Matrix (Fin (r π)) (Fin (M π)) τ.k)
    (hA : uniformly_satisfies (fun π => Fin (r π) × Fin (M π)) fun _ _ ρ j =>
      polynomial_data_structure (fun π => V (ρ π)) fun π τ => A (ρ π) τ (j π).1 (j π).2) :
    grid_index_type V fun π τ => top_determinant_sup τ.v (A π τ) (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ w) :=
  (mm P V _ r A (fun π τ => wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ w) hr (uniform_measure_bound.fin hM) hA fun _ _ ρ hρ j =>
    equiv_gamma_in_lie_algebra _ _ _ _ (fun _ => w) (fun π => (z (ρ π)).b) (fun π => (z (ρ π)).ξ) j (hs.comp hρ) (.const w)).1

theorem val_extension_preserves_weighted_sum (hg : admissible_growth g) (hs : admissible_growth s) (hM : admissible_growth M) (z : ∀ π, matrix_system_data (V π) (g π) (s π) (M π)) :
    grid_index_type V fun π τ => ((z π).map τ.φ).sigma_tendsto_at_top τ.v :=
  have h := dim_of_bounded_functions hg
  (deg_lex_monomial_order.many (I := fun π => Fin (dim (g π) 32) → derivation_on_polynomial_ring (g π) (M π))
    (f := fun π τ a => top_determinant_sup τ.v (((z π).map τ.φ).row.submatrix a id) (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ 32) *
      ∏ i, ((z π).map τ.φ).log_base_ratio τ.v (a i))
    ((uniform_measure_bound.fin (h 32)).measurable_fun_imp ((matrix_dim_is_multiplicative (h 7) hM).finprod_2 ((matrix_dim_is_multiplicative (h 7) hM).finprod_2 (matrix_dim_is_multiplicative (h 17) hM))))
    fun _ _ ρ hρ a => deg_lex_monomial_order.mul
      (matrix_entrywise_preservation mm equiv_gamma_in_lie_algebra ((h 32).comp hρ) (hs.comp hρ) (hM.comp hρ) (fun π => z (ρ π)) 32
        (fun π τ => ((z (ρ π)).map τ.φ).row.submatrix (a π) id) fun _ _ ρ' h_one_le_rho j =>
          row_extraction_preservation al (hg.comp (hρ.comp h_one_le_rho)) (fun π => z (ρ (ρ' π))) (fun π => a (ρ' π) (j π).1) fun π => (j π).2)
      ((deg_lex_monomial_order.many (f := fun π τ i => ((z (ρ π)).map τ.φ).log_base_ratio τ.v (a π i)) (uniform_measure_bound.fin ((h 32).comp hρ))
        fun _ _ ρ' h_one_le_rho i => specific_row_preservation al deg_lex_monomial_order equiv_gamma_in_lie_algebra (hg.comp (hρ.comp h_one_le_rho)) (hs.comp (hρ.comp h_one_le_rho)) (hM.comp (hρ.comp h_one_le_rho))
          (fun π => z (ρ (ρ' π))) fun π => a (ρ' π) (i π)).2.2 fun _ => Finset.univ)).1

end matrix_family_preservation

open matrix_family_preservation in
theorem main_result_43 : triple_mapped_vector_sum_from_valuations := fun al deg_lex_monomial_order tr mm equiv_gamma_in_lie_algebra _ _ _ _ _ _ z hg hs hM =>
  ⟨tr.neg (tr.log (matrix_entrywise_preservation mm equiv_gamma_in_lie_algebra hg hs hM z 1 (fun π τ => (z π).V₁.map τ.φ) fun _ _ ρ _ j =>
      al.atom fun π => (z (ρ π)).V₁ (j π).1 (j π).2)),
    tr.neg (tr.log (matrix_entrywise_preservation mm equiv_gamma_in_lie_algebra (dim_of_bounded_functions hg 2) hs hM z 2 (fun π τ => (z π).V₂.map τ.φ) fun _ _ ρ _ j =>
      al.atom fun π => (z (ρ π)).V₂ (j π).1 (j π).2)),
    tr.max tr.zero (tr.neg (tr.log (val_extension_preserves_weighted_sum al deg_lex_monomial_order mm equiv_gamma_in_lie_algebra hg hs hM z)))⟩

end bounded_height_framework.algebraic_independence_bounding
