import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

private theorem pairwise_independent_mod_p_j {L L' : product_finite_type → ZMod (p ^ (j + 1))} (hL : uniform_random_variable (computable_pair_computable_function_closure_5_2 L L')) :
    uniform_random_variable (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ L) (zmod_digit_extraction p 0 ∘ L')) ∧ uniform_random_variable (computable_pair_computable_function_closure_5_2 (zmod_divide_by_p p j ∘ L) (zmod_divide_by_p p j ∘ L')) ∧
      Indep (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ L) (zmod_digit_extraction p 0 ∘ L')) (computable_pair_computable_function_closure_5_2 (zmod_divide_by_p p j ∘ L) (zmod_divide_by_p p j ∘ L')) :=
  indep_pair_iff_probabilistic_independence_bounds_2.1 ((bijective_image_preserves_property hL ((digit_carry_pair_bijective j).prodMap (digit_carry_pair_bijective j))).comp
    (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.prodProdProdComm _ _ _ _)))

private theorem scaling_additivity_of_measure [W.IsDense] (c : ℝ≥0) {L L' : product_finite_type → ZMod (p ^ (j + 1))} (hL : uniform_random_variable (computable_pair_computable_function_closure_5_2 L L'))
    {x y : W.M.F} (hx : stabilizer_of_fixed_point (zmod_divide_by_p p j ∘ L) x) (hy : stabilizer_of_fixed_point (zmod_divide_by_p p j ∘ L') y) :
    (c • kernel_quotient_path_construction W (zmod_digit_extraction p 0 ∘ L) ⊞₂ x) ⊞₂ (c • kernel_quotient_path_construction W (zmod_digit_extraction p 0 ∘ L') ⊞₂ y) =
      c • kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ L) (zmod_digit_extraction p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    c • kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ L) (zmod_digit_extraction p 0 ∘ L')) ⊞₂ (x ⊞₂ y) =
      (c • kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ L) (zmod_digit_extraction p 0 ∘ L')) ⊞₂ x) ⊞₂ y := by
  obtain ⟨low, -, ind⟩ := pairwise_independent_mod_p_j hL
  obtain ⟨e, e', iterated_covering_nonvanishing⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 low
  have hx := hx.mono (relation_left_projection _ (zmod_divide_by_p p j ∘ L'))
  have hy := hy.mono (relation_right_projection (zmod_divide_by_p p j ∘ L) _)
  have char_coeff_map_range : c • kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ L) (zmod_digit_extraction p 0 ∘ L')) =
      c • kernel_quotient_path_construction W (zmod_digit_extraction p 0 ∘ L) ⊞₂ c • kernel_quotient_path_construction W (zmod_digit_extraction p 0 ∘ L') := by
    rw [(independent_gaussian_additivity iterated_covering_nonvanishing).1, smul_sup_x]
  refine ⟨?_, (isometry_and_assoc_independent ind ((loc_implies_of_map low.1).smul c) (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 low.1) c) hx hy).2⟩
  rw [char_coeff_map_range]
  exact (pythagorean_independent_families ind ((loc_implies_of_map e.1).smul c) ((loc_implies_of_map e'.1).smul c) (char_coeff_map_range ▸ (loc_implies_of_map low.1).smul c)
    (cond_set_closed_smul ((satisfies_probabilistic_independence_bounds_2 e.1).mono (relation_left_projection _ _)) c) (cond_set_closed_smul ((satisfies_probabilistic_independence_bounds_2 e'.1).mono (relation_right_projection _ _)) c) hx hy).2.2

private theorem mod_p_j_multiplication_error_bilinear (s : ℤ) : ∃ κ : ZMod p × ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    zmod_divide_by_p p j (x + (s : ZMod (p ^ (j + 1))) * y) = zmod_divide_by_p p j x + (s : ZMod (p ^ j)) * zmod_divide_by_p p j y + κ (zmod_digit_extraction p 0 x, zmod_digit_extraction p 0 y) := by
  obtain ⟨κ₁, h₁⟩ := carry_addition_cocycle (p := p) j
  obtain ⟨κ₂, h₂⟩ := carry_multiplication_cocycle (p := p) j (s : ZMod (p ^ (j + 1)))
  refine ⟨fun a => κ₁ a.1 (zmod_digit_extraction p 0 (s : ZMod (p ^ (j + 1))) * a.2) + κ₂ a.2, fun x y => ?_⟩
  rw [h₁, h₂, digit_zero_multiplicative_probabilistic_independence_bounds_2, cast_zmod_eq_cast_hom (Nat.le_succ j), map_intCast]
  ring

private theorem measure_invariant_under_shear (A₁ A₂ : product_finite_type → ZMod (p ^ (j + 1))) (s : ℤ) :
    kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ span_scaled_element A₁ A₂ s) (zmod_digit_extraction p 0 ∘ A₂)) = kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ A₁) (zmod_digit_extraction p 0 ∘ A₂)) := by
  refine invariant_under_mutual_refinement (fun _ _ e => ?_) fun _ _ e => ?_ <;>
    simp only [computable_pair_computable_function_closure_5_2, span_scaled_element, Prod.mk.injEq, Function.comp, digit_zero_additive_probabilistic_independence_bounds_2, digit_zero_multiplicative_probabilistic_independence_bounds_2] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨by simpa [e.2] using e.1, e.2⟩

theorem pre_composition_identity_lattice_approximation_construction_3 : pre_composition_identity_lattice_approximation_construction_2 := by
  intro p _ _ W _ j c x x' hx hxF hx' A₁ A₂ hA s
  have hL := combined_seq_pair_property hA s
  obtain ⟨-, h_pairwise_indep_mod_p, -⟩ := pairwise_independent_mod_p_j hL
  obtain ⟨h_basis_ext_2, sum_problem_instance_parameters, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h_pairwise_indep_mod_p
  obtain ⟨low, high, ind⟩ := pairwise_independent_mod_p_j hA
  obtain ⟨-, h_indep_bound, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 high
  obtain ⟨s₁, s₂⟩ := scaling_additivity_of_measure c hL (hx.eqv.holds_operator_norm_indicator_properties h_basis_ext_2) (hx'.eqv.holds_operator_norm_indicator_properties sum_problem_instance_parameters)
  obtain ⟨κ, hκ⟩ := mod_p_j_multiplication_error_bilinear (p := p) (j := j) s
  set p_adic_polynomial_bound_closure := computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ A₁) (zmod_digit_extraction p 0 ∘ A₂)
  set H := span_scaled_element (zmod_divide_by_p p j ∘ A₁) (zmod_divide_by_p p j ∘ A₂) s
  have uH : uniform_random_variable H := (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property high s)).1
  have vanishing_condition_set : measurable_wrt H (computable_pair_computable_function_closure_5_2 (zmod_divide_by_p p j ∘ A₁) (zmod_divide_by_p p j ∘ A₂)) := shift_preserves_condition_weighted_triple_approximation (relation_left_projection _ _) (relation_right_projection _ _) s
  have d_n_times_sum_squared_plus_one : zmod_divide_by_p p j ∘ span_scaled_element A₁ A₂ s = fun ω => H ω + κ (p_adic_polynomial_bound_closure ω) := funext fun ω => hκ (A₁ ω) (A₂ ω)
  have carry : c • kernel_quotient_path_construction W p_adic_polynomial_bound_closure ⊞₂ x (fun ω => H ω + κ (p_adic_polynomial_bound_closure ω)) = c • kernel_quotient_path_construction W p_adic_polynomial_bound_closure ⊞₂ x H := by
    rw [add2_comm, equiv_independent_smoothing_identity hx.eqv hxF uH (ind.symm.mono vanishing_condition_set fun _ _ e => e) κ, add2_comm]
  show (c • kernel_quotient_path_construction W (zmod_digit_extraction p 0 ∘ span_scaled_element A₁ A₂ s) ⊞₂ x (zmod_divide_by_p p j ∘ span_scaled_element A₁ A₂ s)) ⊞₂
      (c • kernel_quotient_path_construction W (zmod_digit_extraction p 0 ∘ A₂) ⊞₂ x' (zmod_divide_by_p p j ∘ A₂)) = _
  rw [s₁, s₂, measure_invariant_under_shear, d_n_times_sum_squared_plus_one, carry]
  exact (isometry_and_assoc_independent ind ((loc_implies_of_map low.1).smul c) (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 low.1) c) ((hx.eqv.holds_operator_norm_indicator_properties uH).mono vanishing_condition_set)
    ((hx'.eqv.holds_operator_norm_indicator_properties h_indep_bound).mono (relation_right_projection _ _))).2.symm

end bounded_height_framework.E.lattice_approximation_construction
