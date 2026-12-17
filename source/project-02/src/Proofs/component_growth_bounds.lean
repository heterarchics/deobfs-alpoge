import Proofs.definability_matrix_transfer

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding.kappa_bounds_and_preservation

open scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure definability_matrix_transfer
open scheme_height_bounds.binary_tree (top_determinant_sup height_bound_valuation_norm_height_bounds column_update_ratio)

variable {P : Type} [has_nat_size P] {V : P → Type} (al : measurable_function_class) (deg_lex_monomial_order : ratio_suprema_closure) (tr : log_ratio_closure) (mm : matrix_weighted_sum_identity)
  {S : P → hyperbolic_graph_data}

theorem size_decomposition (T : hyperbolic_graph_data) :
    sz T = T.g + T.n₀ + T.n₁ + T.A + T.m + T.s + T.r + T.M + T.M' + T.M₁ + T.L + T.L' + T.L₁ := rfl

section

variable (hS : admissible_growth S)
include hS

theorem g_component : admissible_growth fun π => (S π).g := hS.of_size_dominated fun π => by rw [size_decomposition, size_nat_eq_self]; omega
theorem n0_component : admissible_growth fun π => (S π).n₀ := hS.of_size_dominated fun π => by rw [size_decomposition, size_nat_eq_self]; omega
theorem n1_component : admissible_growth fun π => (S π).n₁ := hS.of_size_dominated fun π => by rw [size_decomposition, size_nat_eq_self]; omega
theorem A_component : admissible_growth fun π => (S π).A := hS.of_size_dominated fun π => by rw [size_decomposition, size_nat_eq_self]; omega
theorem witt_vector_twist : admissible_growth fun π => (S π).m := hS.of_size_dominated fun π => by rw [size_decomposition, size_nat_eq_self]; omega
theorem s_component : admissible_growth fun π => (S π).s := hS.of_size_dominated fun π => by rw [size_decomposition, size_nat_eq_self]; omega
theorem r_component : admissible_growth fun π => (S π).r := hS.of_size_dominated fun π => by rw [size_decomposition, size_nat_eq_self]; omega
theorem M_component : admissible_growth fun π => (S π).M := hS.of_size_dominated fun π => by rw [size_decomposition, size_nat_eq_self]; omega
theorem m_prime_is_bounded : admissible_growth fun π => (S π).M' := hS.of_size_dominated fun π => by rw [size_decomposition, size_nat_eq_self]; omega
theorem m_one_is_bounded : admissible_growth fun π => (S π).M₁ := hS.of_size_dominated fun π => by rw [size_decomposition, size_nat_eq_self]; omega

theorem dim_g_of_bounded_weight_is_bounded {w : P → ℕ} (hw : admissible_growth w) : admissible_growth fun π => dim (S π).g (w π) := ((admissible_growth.const 2).mul hw).sub_2.mul (g_component hS).sub_2
theorem two_n0_plus_n1_minus_one_bounded : admissible_growth fun π => 2 * (S π).n₀ + (S π).n₁ - 1 := (((admissible_growth.const 2).mul (n0_component hS)).add (n1_component hS)).sub_2
theorem two_n0_plus_n1_plus_one_bounded : admissible_growth fun π => 2 * (S π).n₀ + (S π).n₁ + 1 :=
  (((admissible_growth.const 2).mul (n0_component hS)).add (n1_component hS)).add (.const 1)

theorem of_S_is_bounded_kappa_bounds_and_preservation_2 : uniform_measure_bound fun π => span_structure (S π) :=
  ((uniform_measure_bound.fin (dim_g_of_bounded_weight_is_bounded hS (n0_component hS))).finprod_2 ((uniform_measure_bound.fin (dim_g_of_bounded_weight_is_bounded hS (n0_component hS))).finprod_2 (uniform_measure_bound.fin (dim_g_of_bounded_weight_is_bounded hS (n1_component hS))))).growth_bound_finset_sum
    (((uniform_measure_bound.fin (dim_g_of_bounded_weight_is_bounded hS (.const 2))).finprod_2 (uniform_measure_bound.fin (dim_g_of_bounded_weight_is_bounded hS (two_n0_plus_n1_minus_one_bounded hS)))).growth_bound_finset_sum (uniform_measure_bound.fin (dim_g_of_bounded_weight_is_bounded hS (two_n0_plus_n1_plus_one_bounded hS))))

theorem of_S_is_bounded_kappa_bounds_and_preservation_3 : uniform_measure_bound fun π => extended_index_type_main_conjecture_and_valuation_frame (S π) :=
  (uniform_measure_bound.fin (dim_g_of_bounded_weight_is_bounded hS (.const 2))).growth_bound_finset_sum ((uniform_measure_bound.fin (dim_g_of_bounded_weight_is_bounded hS (two_n0_plus_n1_minus_one_bounded hS))).finprod_2
    (((uniform_measure_bound.fin (dim_g_of_bounded_weight_is_bounded hS (two_n0_plus_n1_plus_one_bounded hS))).measurable_fun_imp (of_S_is_bounded_kappa_bounds_and_preservation_2 hS)).finprod_2 (uniform_measure_bound.fin (dim_g_of_bounded_weight_is_bounded hS (two_n0_plus_n1_plus_one_bounded hS)))))

end

variable (z : ∀ π, coefficient_bundle (V π) (S π)) (ν : P → ℕ)

include al

theorem with_index_and_type (i : ∀ π, Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1))) (t : ∀ π, span_structure (S π)) :
    polynomial_data_structure V fun π τ => ((z π).map τ.φ).eval_term (ν π) (i π) (t π) := by
  refine al.elim (f := fun π τ t => ((z π).map τ.φ).eval_term (ν π) (i π) t) t (fun _ _ ρ _ t => ?_) fun _ _ ρ _ t =>
    al.elim (f := fun π τ t => ((z (ρ π)).map τ.φ).eval_term (ν (ρ π)) (i (ρ π)) (.inr t)) t
      (fun _ _ ρ' _ t => ?_) fun _ _ ρ' _ t => ?_
  all_goals simp only [coefficient_bundle.eval_term, coefficient_bundle.map, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Matrix.map_apply]
  · exact al.mul (al.sub (al.mul (al.atom _) (al.atom _)) (al.mul (al.atom _) (al.atom _))) (al.atom _)
  · exact definite_description_piecewise al _ (al.mul (al.atom _) (al.atom _)) al.zero
  · exact al.mul (al.atom _) (al.atom _)

theorem with_dim_two_index (hS : admissible_growth S) (i : ∀ π, Fin (dim (S π).g 2)) (t : ∀ π, extended_index_type_main_conjecture_and_valuation_frame (S π)) :
    polynomial_data_structure V fun π τ => ((z π).map τ.φ).vanishing_step (ν π) (i π) (t π) := by
  refine al.elim (f := fun π τ t => ((z π).map τ.φ).vanishing_step (ν π) (i π) t) t (fun _ _ ρ _ t => ?_) fun _ _ ρ hρ t => ?_
  all_goals simp only [coefficient_bundle.vanishing_step, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
  · exact definite_description_piecewise al _ al.one al.zero
  · exact al.det ((dim_g_of_bounded_weight_is_bounded hS (two_n0_plus_n1_plus_one_bounded hS)).comp hρ) fun _ _ ρ' _ j => update_col_preserves_definability al
      (fun π τ => (((z (ρ (ρ' π))).map τ.φ).eval_term (ν (ρ (ρ' π)))).submatrix id (t (ρ' π)).2.1) _ _ _ _
      (with_index_and_type al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (fun π => (j π).1) fun π => (t (ρ' π)).2.1 (j π).2)
      (al.mul (al.atom fun π => (z (ρ (ρ' π))).A (i (ρ (ρ' π))) ((S (ρ (ρ' π))).σ (j π).1))
        (al.atom fun π => (z (ρ (ρ' π))).D (t (ρ' π)).1 ((S (ρ (ρ' π))).σ (j π).1)))

theorem with_type_and_large_index (hS : admissible_growth S) (t : ∀ π, span_structure (S π)) (j : ∀ π, Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1))) :
    polynomial_data_structure V fun π τ => ((z π).map τ.φ).mv_polynomial_var_image (ν π) (t π) (j π) := by
  simp only [coefficient_bundle.mv_polynomial_var_image]
  exact al.div (al.det (dim_g_of_bounded_weight_is_bounded hS (two_n0_plus_n1_plus_one_bounded hS)) fun _ _ ρ _ l => update_row_preserves_definability al
      (fun π τ => ((z (ρ π)).map τ.φ).E.submatrix id (S (ρ π)).σ) _ _ _ _
      (al.atom fun π => (z (ρ π)).E (l π).1 ((S (ρ π)).σ (l π).2))
      (with_index_and_type al (fun π => z (ρ π)) (fun π => ν (ρ π)) (fun π => (l π).2) fun π => t (ρ π)))
    (al.det (dim_g_of_bounded_weight_is_bounded hS (two_n0_plus_n1_plus_one_bounded hS)) fun _ _ ρ _ l => al.atom fun π => (z (ρ π)).E (l π).1 ((S (ρ π)).σ (l π).2))

include deg_lex_monomial_order

theorem with_m_and_j (m : P → ℕ → ℕ) (j : P → ℕ) (hm : admissible_growth fun π => m π (j π)) (t : ∀ π, span_structure (S π)) :
    grid_index_type V fun π τ => ((z π).map τ.φ).lemma_nat_inequality τ.v (m π) (j π) (t π) :=
  deg_lex_monomial_order.elim (f := fun π τ t => ((z π).map τ.φ).lemma_nat_inequality τ.v (m π) (j π) t) t
    (fun _ _ ρ hρ _ => deg_lex_monomial_order.inv (deg_lex_monomial_order.pow (deg_lex_monomial_order.atom (al.atom fun π => (z (ρ π)).q)) (hm.comp hρ))) fun _ _ ρ _ t =>
    deg_lex_monomial_order.elim (f := fun π τ t => ((z (ρ π)).map τ.φ).lemma_nat_inequality τ.v (m (ρ π)) (j (ρ π)) (.inr t)) t
      (fun _ _ ρ' _ _ => deg_lex_monomial_order.inv (deg_lex_monomial_order.atom (al.atom fun π => (z (ρ (ρ' π))).q))) fun _ _ _ _ _ => deg_lex_monomial_order.zero

include tr in
theorem with_bounded_m (hS : admissible_growth S) (m : P → ℕ → ℕ) {c : P → ℕ} (hc : admissible_growth c) (hm : ∀ π j, m π j ≤ c π) :
    is_log_ratio_of_suprema V fun π τ => ((z π).map τ.φ).perturbed_point τ.v (ν π) (m π) :=
  tr.log (deg_lex_monomial_order.max deg_lex_monomial_order.one (deg_lex_monomial_order.many
    (I := fun π => span_structure (S π) × {j : Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1)) // j.1 < ν π})
    (f := fun π τ x => τ.v (((z π).map τ.φ).mv_polynomial_var_image (ν π) x.1 x.2) * ((z π).map τ.φ).lemma_nat_inequality τ.v (m π) x.2.1 x.1)
    ((of_S_is_bounded_kappa_bounds_and_preservation_2 hS).finprod_2 ((uniform_measure_bound.fin (dim_g_of_bounded_weight_is_bounded hS (two_n0_plus_n1_plus_one_bounded hS))).subtype_bounded _)) fun _ _ ρ hρ x => deg_lex_monomial_order.mul
      (deg_lex_monomial_order.atom (with_type_and_large_index al (fun π => z (ρ π)) (fun π => ν (ρ π)) (hS.comp hρ) (fun π => (x π).1) fun π => (x π).2))
      (with_m_and_j al deg_lex_monomial_order (fun π => z (ρ π)) (fun π => m (ρ π)) (fun π => (x π).2.1)
        ((hc.comp hρ).weight_dominate fun _ => hm _ _) fun π => (x π).1)).1)

include mm

theorem with_type (hS : admissible_growth S) (t : ∀ π, extended_index_type_main_conjecture_and_valuation_frame (S π)) : grid_index_type V fun π τ => ((z π).map τ.φ).weight_function_coefficient_bundle_construction_2 τ.v (ν π) (t π) :=
  deg_lex_monomial_order.elim (f := fun π τ t => ((z π).map τ.φ).weight_function_coefficient_bundle_construction_2 τ.v (ν π) t) t (fun _ _ _ _ _ => deg_lex_monomial_order.one) fun _ _ ρ hρ _ =>
    deg_lex_monomial_order.inv (mm _ _ _ _ (fun π τ => ((z (ρ π)).map τ.φ).eval_term (ν (ρ π))) (fun _ _ => 1)
      ((dim_g_of_bounded_weight_is_bounded hS (two_n0_plus_n1_plus_one_bounded hS)).comp hρ) (of_S_is_bounded_kappa_bounds_and_preservation_2 (hS.comp hρ)) (fun _ _ ρ' _ j =>
        with_index_and_type al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (fun π => (j π).1) fun π => (j π).2)
      fun _ _ _ _ _ => deg_lex_monomial_order.one).1

include tr

theorem basic_2 (hS : admissible_growth S) : is_log_ratio_of_suprema V fun π τ => ((z π).map τ.φ).root_element τ.v (ν π) :=
  tr.log (deg_lex_monomial_order.max deg_lex_monomial_order.one (deg_lex_monomial_order.many (f := fun π τ a => column_update_ratio τ.v (((z π).map τ.φ).vanishing_step (ν π))
    (((z π).map τ.φ).weight_function_coefficient_bundle_construction_2 τ.v (ν π)) (((z π).map τ.φ).p a)) (uniform_measure_bound.fin (r_component hS)) fun _ _ ρ hρ a =>
      (mm _ _ _ _ (fun π τ => ((z (ρ π)).map τ.φ).vanishing_step (ν (ρ π))) (fun π τ => ((z (ρ π)).map τ.φ).weight_function_coefficient_bundle_construction_2 τ.v (ν (ρ π)))
        ((dim_g_of_bounded_weight_is_bounded hS (.const 2)).comp hρ) (of_S_is_bounded_kappa_bounds_and_preservation_3 (hS.comp hρ))
        (fun _ _ ρ' h_one_le_rho j => with_dim_two_index al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (hS.comp (hρ.comp h_one_le_rho))
          (fun π => (j π).1) fun π => (j π).2)
        fun _ _ ρ' h_one_le_rho j => with_type al deg_lex_monomial_order mm (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π)))
          (hS.comp (hρ.comp h_one_le_rho)) j).2.2 (fun π τ => ((z (ρ π)).map τ.φ).p (a π))
        ⟨uniform_measure_bound.fin ((dim_g_of_bounded_weight_is_bounded hS (.const 2)).comp hρ),
          al.atom fun p : Σ π, Fin (dim (S (ρ π)).g 2) => (z (ρ p.1)).p (a p.1) p.2⟩).1)

end bounded_height_framework.algebraic_independence_bounding.kappa_bounds_and_preservation
