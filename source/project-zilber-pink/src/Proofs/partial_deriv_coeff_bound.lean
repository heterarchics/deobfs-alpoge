import Proofs.diophantine_approximation_bounds_5
import Proofs.algebraic_dependence_eval

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.algebraic_dependence_evaluation.H
export almost_complex_lattice_automorphic.conjecture_hypothesis_coercions (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar null_space_span_bound_patching_and_fixed_points structure_ambient_group_axioms theta_function_properties_trace_identities_and_valuation_bounds definable_lattice_transfer quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation submodule_membership_bound_matrix_determinant_diophantine_approximation def_conjecture_hypothesis_coercions_4 bounded_skew_adjoint_approximation height_bound_sum_elim embedding_data_multivariate_system_framework analytic_set_structure nonvanishing_scalar_existence homogeneous_polynomial_division inductive_span_step uniform_span_bound compatible_family_truncated_gauge_approximation linear_independent_span_extension galois_conjugate_height_transfer existence_of_galois_span_family linear_independence_span_bound)
open MvPolynomial Matrix W W.weighted_homogeneous_constructions smoothness_elimination_density.A Filter Topology
variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}

theorem coeff_complex_height_bound [Fintype τ] [DecidableEq τ] (M : Option τ × κ → ℕ) (D : ℕ) (hM : ∀ i, M i ≤ D) (w : decision_tree_structure (Option τ) d → ℂ) {B : ℝ}
    (hw : ∀ μ, bounded_integral_element_conjecture_hypothesis_coercions B (w μ)) (ν : κ →₀ ℕ) : bounded_integral_element_conjecture_hypothesis_coercions (Fintype.card (decision_tree_structure (Option τ) d) + (d + d * (Fintype.card κ * D)) + B)
      ((aeval (L (M ·)) (pderiv none (G w))).coeff ν) := by
  choose c c1 c2 using fun μ : decision_tree_structure _ d => coeff_natural_bound M D hM μ ν
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (Option τ) ℂ →ₗ[ℂ] ℂ, ∀ F, φ F = (aeval (L (M ·)) (pderiv none F)).coeff ν :=
    ⟨lcoeff ℂ ν ∘ₗ (aeval (L (M ·))).toLinearMap ∘ₗ (pderiv none).toLinearMap, fun _ => rfl⟩
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have := conjecture_hypothesis_coercions.P.linear_combination_of_evaluations (B' := Fintype.card (decision_tree_structure (Option τ) d) + (d + d * (Fintype.card κ * D))) Finset.univ (fun μ => c μ) w
    (fun μ _ => hw μ) ((Finset.sum_le_card_nsmul _ _ (d * (Fintype.card κ * D + 1) ^ d : ℝ) fun μ _ => by
      rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast c1 μ).trans (by
      rw [Finset.card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      gcongr
      exacts [ex _, ex _, Real.add_one_le_exp _]))
  rw [← hφ, linear_map_applied_to_homogeneous_combination]
  simpa only [hφ, c2, Int.cast_natCast, dotProduct] using this
theorem property_R_monotone [Fintype τ] [DecidableEq τ] {e Δ Q N : ℕ} {B : ℝ} (h : theta_function_properties_trace_identities_and_valuation_bounds Y 1 z e Δ Q B) (hB : 0 ≤ B) (hQ : d ≤ Q) (M : Option τ × κ → ℕ)
    (D : ℕ) (hM : ∀ i, M i ≤ D) (hN : Fintype.card (decision_tree_structure (Option τ) d) = N) (v : decision_tree_structure _ d → ℂ) (boolean_component_weight : respects_quadratic_scaling Y z (M ·) (G v))
    (φ : _ →ₗ[ℂ] ℂ) (h0 : φ (G v) ≠ 0) : ∃ v : decision_tree_structure _ d → ℂ, respects_quadratic_scaling Y z (M ·) (G v) ∧ φ (G v) ≠ 0 ∧ ∀ ν,
      bounded_integral_element_conjecture_hypothesis_coercions (N + (d + d * (Fintype.card κ * D)) + N * (d * (Fintype.card κ * D + B) + N)) ((aeval (L (M ·)) (pderiv none (G v))).coeff ν) := by
  obtain ⟨S, sY, s1, s2⟩ := h.special_mu_set
  choose! l p_adic_prime_nonzero l1 using s1
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have zc : ∀ y ∈ S, l y • z y ∈ polynomial_closure Y 1 z := fun y hy P hP => hP _ ⟨y, sY hy, l y, by simp [_root_.funext_iff]⟩
  have sp := conjecture_hypothesis_coercions.P.null_space_span_bound_bounded_integral_element S _ (fun y (μ : decision_tree_structure _ d) => eval (linear_map_lift (M ·) (l y • z y)) (monomial_to_poly μ)) (d * (Fintype.card κ * D + B)) N
    (by positivity) (fun y μ => by
      rw [monomial_to_poly, eval_monomial, one_mul, Finsupp.prod_pow]
      refine conjecture_hypothesis_coercions.P.mono (conjecture_hypothesis_coercions.P.height_prod_le _ _ (fun o => μ.1 o * (Fintype.card κ * D + B)) fun o _ => conjecture_hypothesis_coercions.P.pow ?_ _) ?_
      · simpa [linear_map_lift] using conjecture_hypothesis_coercions.P.linear_combination_of_evaluations Finset.univ (fun i => M (o, i)) _ (fun i _ => l1 y y.2 i) (le_trans (by
          simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (M (o, i) : ℝ)) D fun i _ => Nat.cast_le.2 (hM _))
          (ex (Fintype.card κ * D)))
      · rw [← Finset.sum_mul, ← Nat.cast_sum, monomial_sum_finsupp_to_prod])
    ((Submodule.finrank_le _).trans (by simpa using hN.le)) v fun y => (eval_applied_to_homogeneous_combination _ v).symm.trans (boolean_component_weight _ (zc y y.2))
  rw [linear_map_applied_to_homogeneous_combination] at h0
  obtain ⟨w, ⟨w_of_EE_identity, w_of_WEx_identity⟩, w_is_grade_zero⟩ := one_point_case_split_teichmuller_lift_aggregation sp h0
  rw [← linear_map_applied_to_homogeneous_combination] at w_is_grade_zero
  refine ⟨w, vanishing_iff_conditions.1 ((weighted_homogeneous_kernel_iff_vanishes_on_u (aeval_preserves_homogeneity_algebraic_dependence_evaluation _ (linear_combination_is_homogeneous w))).2 (s2 d hQ _ (aeval_preserves_homogeneity_algebraic_dependence_evaluation _ (linear_combination_is_homogeneous w)) fun y hy => ?_)), w_is_grade_zero, fun ν => ?_⟩
  · have := (eval_applied_to_homogeneous_combination _ w).trans (w_of_EE_identity ⟨y, hy⟩)
    rw [linear_form_scaling, homogeneous_eval_scalar_mul (linear_combination_is_homogeneous w)] at this
    rw [aeval_linear_form_commutes]
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (p_adic_prime_nonzero y hy))
  · have := coeff_complex_height_bound M D hM w w_of_WEx_identity ν
    rwa [hN] at this
theorem homogeneous_polynomial_division_exists : homogeneous_polynomial_division := by
  classical
  refine fun e => ⟨((e + 1) ^ (e + 1) + 1) * (e + 2) * 9, fun A κ _ Y z Δ B hB h hs => ?_⟩
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  obtain ⟨d, hδ⟩ : ∃ d, (e + 1) * (Δ * (e + 1) ^ e) = d := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (decision_tree_structure (Option (Fin (e + 1))) d) = N := ⟨_, rfl⟩
  have d1 : d + 1 ≤ (Δ + 2) ^ (E + 1) := by
    have : E < (Δ + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : ∀ j ≤ e + 2, (d + 1) ^ j ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := fun j hj =>
    (Nat.pow_le_pow_right (by omega) hj).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left d1 _)
  have d3 := (hN ▸ card_degree_d_monomials_le _ d).trans (d2 _ (by simp))
  have D4_vec_mul_injective := d2 1 (by omega)
  have complex_sum_bounded_by := (Nat.pow_le_pow_left (by omega : d - 1 + 1 ≤ d + 1) e).trans (d2 e (by omega))
  have derivation_six_is_zero : Δ + 2 ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := Nat.le_self_pow (by positivity) _
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have zero_pos_def : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have w_of_EE_identity : (Δ + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) :=
    le_self_pow₀ (by linarith) (by positivity)
  have w_of_WEx_identity : (((Δ + 2) ^ ((E + 1) * (e + 2)) : ℕ) : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [pow_mul] at h
  rw [pow_mul, pow_mul (_ : ℝ)]
  generalize (Δ + 2) ^ ((E + 1) * (e + 2)) = U at *
  generalize (Δ + Fintype.card κ + B + 2 : ℝ) ^ ((E + 1) * (e + 2)) = W at *
  have triple_product_of_t_minus_one_is_zero : U + U * U ≤ U ^ 9 := le_trans (by nlinarith [Nat.mul_le_mul_right (U * U) (show 2 ≤ U by omega)])
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 9))
  rw [pow_one] at D4_vec_mul_injective
  have hW := rational_num_bound N d _ B W (Nat.cast_nonneg _) (Nat.cast_nonneg _) c0 hB (le_trans (Nat.cast_le.2 d3) w_of_WEx_identity)
    (le_trans (Nat.cast_le.2 (by omega : d ≤ U)) w_of_WEx_identity) (by linarith) (by linarith) (by linarith)
  choose 𝒟 e1 e2 using fun y : Y => show ∃ 𝒟 : MvPolynomial κ ℂ, eval (z y) 𝒟 ≠ 0 ∧ 𝒟.IsHomogeneous (d - 1) ∧
      (∀ μ, bounded_integral_element_conjecture_hypothesis_coercions (W ^ 9) (𝒟.coeff μ)) ∧ ∀ k f i (P Q : MvPolynomial κ ℂ), Int Y Set.univ k f z → P.IsHomogeneous (i + k) →
      Q.IsHomogeneous i → (∃ y ∈ Y, eval (z y) Q ≠ 0) → (∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) 𝒟 = eval (z y) R by
    obtain ⟨Φ, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := hs y y.2
    have : IsDomain (PerfectoidData Y 1 z) := weighted_eval_range_is_domain h.divisor_x_is_variable ⟨y, y.2⟩
    rw [← variety_as_common_zeros, ← p2] at ad_H_is_diagonalizable
    obtain ⟨M, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, v, transfer_integral_closure, galois_analytic_div⟩ := index_type_constructor h.deg p1 pow_four_le_two_pow ad_H_is_diagonalizable (p2 ▸ two_pow_le_ack_three) (fun P hP => hP _ ⟨y, y.2, 1, by simp [p2]⟩) hδ hN
    obtain ⟨w, t1, t2, sum_bounded_by_next_growth⟩ := property_R_monotone h hB (by omega) M _ m1 hN v transfer_integral_closure _ galois_analytic_div
    exact ⟨_, by rw [aeval_linear_form_commutes, ← p2, ← finset_product_norm_ratio_alt_form]; exact t2, aeval_preserves_homogeneity_algebraic_dependence_evaluation _ (linear_combination_is_homogeneous w).pderiv, fun μ => conjecture_hypothesis_coercions.P.mono (sum_bounded_by_next_growth μ) (by push_cast; exact hW),
      partial_derivative_divisibility double_poly_map ad_J_is_idempotent_cubed galois_division_valuation (linear_combination_is_homogeneous w) t1⟩
  obtain ⟨m, m1, I, ⟨J, delta_x_expansion_sum⟩, delta_eq_difference⟩ := bounded_independent_columns_decomposition (fun y q : Y => eval (z y) (𝒟 q)) (Δ * (d - 1 + 1) ^ e) fun r J left_kernel_of_one_minus_eps =>
    h.deg (d - 1) r (fun i => 𝒟 (J i)) (fun i => (e2 (J i)).1) left_kernel_of_one_minus_eps
  refine ⟨d - 1, m, 𝒟 ∘ J, le_trans (add_le_add (by omega) (m1.trans (Nat.mul_le_mul (by omega) complex_sum_bounded_by))) triple_product_of_t_minus_one_is_zero, fun y hy => ?_,
    fun j => e2 (J j)⟩
  obtain ⟨c, hc⟩ := delta_eq_difference J delta_x_expansion_sum ⟨y, hy⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hc ⟨y, hy⟩).symm.trans_ne (e1 ⟨y, hy⟩))
  exact ⟨j, right_ne_zero_of_mul hj⟩

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.algebraic_dependence_evaluation.H
