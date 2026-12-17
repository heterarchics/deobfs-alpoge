import Mathlib
import Proofs.gamma_transform_vanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.I

open scoped MatrixGroups

noncomputable section

namespace rational_matrix_integer_scaling

theorem rational_denominator_divides_gives_integer (x : ℚ) (t : ℕ) (h : x.den ∣ t) : ∃ m : ℤ, (m : ℚ) = (t : ℚ) * x := by
  obtain ⟨s, rfl⟩ := h
  refine ⟨x.num * s, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num x]
  ring

theorem rational_matrix_integer_scaling_2 (q : Matrix (Fin 2) (Fin 2) ℚ) :
    ∃ (D : ℚ) (g : Matrix (Fin 2) (Fin 2) ℤ), 0 < D ∧ ∀ r s, (g r s : ℚ) = D * q r s := by
  have ht : 0 < ∏ p : Fin 2 × Fin 2, (q p.1 p.2).den :=
    Finset.prod_pos fun p _ => (q p.1 p.2).den_pos
  have hd : ∀ r s, (q r s).den ∣ ∏ p : Fin 2 × Fin 2, (q p.1 p.2).den := fun r s =>
    Finset.dvd_prod_of_mem (fun p : Fin 2 × Fin 2 => (q p.1 p.2).den) (Finset.mem_univ (r, s))
  choose m hm using fun r s => rational_denominator_divides_gives_integer (q r s) _ (hd r s)
  exact ⟨_, m, by exact_mod_cast ht, hm⟩

theorem zero_implies_zero (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) (h : epsilon_lift θ z w = 0) :
    pairing_with_nu_definition θ z w = 0 := by
  unfold epsilon_lift at h
  have hz : discriminant_at_z z ≠ 0 := ModularForm.discriminant_ne_zero _
  have hw : discriminant_at_z w ≠ 0 := ModularForm.discriminant_ne_zero _
  exact (pow_eq_zero_iff (n := 6) (by norm_num)).1
    ((mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hw)).resolve_right hz)

theorem linear_equiv_scalar_ratio (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (b s : Fin 3 → ℚ) (hb : b ≠ 0) (e : ℚ)
    (he : 0 < e) (t : ℕ) (h : (t : ℚ) • s = θ (e • b)) :
    0 < (t : ℚ) / e ∧ θ b = ((t : ℚ) / e) • s := by
  have h2 : θ b = ((t : ℚ) / e) • s := by
    rw [map_smul] at h
    have : θ b = e⁻¹ • (e • θ b) := by rw [smul_smul, inv_mul_cancel₀ he.ne', one_smul]
    rw [this, ← h, smul_smul, div_eq_inv_mul]
  refine ⟨lt_of_le_of_ne (div_nonneg (Nat.cast_nonneg _) he.le) (fun h0 => hb ?_), h2⟩
  rw [← h0, zero_smul] at h2
  exact θ.injective (h2.trans θ.map_zero.symm)

theorem combined_analytic_property_from_nonempty (leading_monomial_dom : theta_preserves_bilinear_form_determinant_condition) (h_alg_dependence_2 : theta_jacobian_formula) (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))
    (lam mu a c a' c' : ℚ) (commutator_in_r : ∀ p r, θ (commutator_x p r) = commutator_x (θ p) (θ r)) (hl : 0 < lam)
    (hm : 0 < mu) (h1 : θ ![1, 0, 0] = lam • e_is_idempotent a c) (h2 : θ ![0, 0, 1] = mu • e_is_idempotent a' c') :
    ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ∀ z w : ℂ, epsilon_lift θ z w = 0 → mobius_fixed_point g w z := by
  have implies_sum_bounds := (leading_monomial_dom θ lam mu a c a' c' commutator_in_r hl hm h1 h2).1
  have h_w_nonneg : c * a' - a * c' ≠ 0 := by
    intro h0
    rw [h0] at implies_sum_bounds
    norm_num at implies_sum_bounds
  have hL : lam * (c * a' - a * c') ≠ 0 := mul_ne_zero hl.ne' h_w_nonneg
  obtain ⟨D, g, hD, hg⟩ := rational_matrix_integer_scaling_2 !![-c', a'; -(lam * (c * a' - a * c')) * c,
    (lam * (c * a' - a * c')) * a]
  refine ⟨g, fun z w hz => ?_⟩
  have h_poly_eval_2 := zero_implies_zero θ z w hz
  rw [h_alg_dependence_2 θ lam mu a c a' c' commutator_in_r hl hm h1 h2 z w] at h_poly_eval_2
  have h_kernel_5 : (lam : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have opaque_X_property_from_group_data := (pow_eq_zero_iff (n := 2) (by norm_num)).1 ((mul_eq_zero.1 h_poly_eval_2).resolve_left h_kernel_5)
  have h_local_bound : (((lam * (c * a' - a * c') : ℚ)) : ℂ) ≠ 0 := by exact_mod_cast hL
  have key := (div_eq_iff h_local_bound).1 (sub_eq_zero.1 opaque_X_property_from_group_data)
  have alg_elem_in_bot_over_alg_closed : ∀ r s, ((g r s : ℤ) : ℂ) = ((D * (!![-c', a'; -(lam * (c * a' - a * c')) * c,
      (lam * (c * a' - a * c')) * a] : Matrix (Fin 2) (Fin 2) ℚ) r s : ℚ) : ℂ) := fun r s => by
    rw [← hg r s, Rat.cast_intCast]
  refine ⟨?_, ?_⟩
  · have differentiability_of_matrix_determinant : ((g.det : ℤ) : ℚ) = D ^ 2 * (lam * (c * a' - a * c') ^ 2) := by
      rw [Matrix.det_fin_two]
      push_cast
      rw [hg, hg, hg, hg]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      ring
    have hpos : (0 : ℚ) < D ^ 2 * (lam * (c * a' - a * c') ^ 2) :=
      mul_pos (pow_pos hD 2)
        (mul_pos hl (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h_w_nonneg))))
    rw [← differentiability_of_matrix_determinant] at hpos
    exact_mod_cast hpos
  · rw [alg_elem_in_bot_over_alg_closed, alg_elem_in_bot_over_alg_closed, alg_elem_in_bot_over_alg_closed, alg_elem_in_bot_over_alg_closed]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast at key ⊢
    linear_combination (D : ℂ) * key

theorem vec3_first_entry_scalar (e : ℚ) : (![e, 0, 0] : Fin 3 → ℚ) = e • ![1, 0, 0] := by
  ext j; fin_cases j <;> simp

theorem vec3_last_entry_scalar (e : ℚ) : (![0, 0, e] : Fin 3 → ℚ) = e • ![0, 0, 1] := by
  ext j; fin_cases j <;> simp

end rational_matrix_integer_scaling

open rational_matrix_integer_scaling

theorem property_holds_theta_vanishing_modular_invariance (b_norm_bound : subalgebra_closure_property) (norm_bound_4 : scaled_vector_in_subalgebra) (term_ryqoma : coordinate_axis_decomposition) {n : ℕ} (X : mirror_pair_structure n) : surjectivity_at_site X := by
  intro i hi p
  obtain ⟨⟨h_gamma_lt, poly_q, h_eq_image, hg1, e1, he1, hx1⟩, ⟨h_intro_104, lie_adjoint_and_bilinear_forms, surj_witness_3, hg2, e2, e2_intertwining, hx2⟩⟩ := term_ryqoma n X i hi
  have m1 := norm_bound_4 n X h_gamma_lt poly_q h_eq_image hg1
  have double_poly_map := norm_bound_4 n X h_intro_104 lie_adjoint_and_bilinear_forms surj_witness_3 hg2
  obtain ⟨-, bound_add_diophantine_approximation_bounds_7, aeval_scaling_homogeneous_norm_and_integral_dependence, commutator_in_r⟩ := b_norm_bound n X.α0 X.S0
  refine ⟨(p 0 / e1) • scaled_quadratic_vector h_gamma_lt poly_q X.S0 + ((p 1 / (2 * e1 * e2)) •
      pointwise_cross_product_derivation_bracket_main_results (scaled_quadratic_vector h_gamma_lt poly_q X.S0) (scaled_quadratic_vector h_intro_104 lie_adjoint_and_bilinear_forms X.S0) + (p 2 / e2) • scaled_quadratic_vector h_intro_104 lie_adjoint_and_bilinear_forms X.S0),
    bound_add_diophantine_approximation_bounds_7 _ (aeval_scaling_homogeneous_norm_and_integral_dependence _ _ m1) _ (bound_add_diophantine_approximation_bounds_7 _ (aeval_scaling_homogeneous_norm_and_integral_dependence _ _ (commutator_in_r _ m1 _ double_poly_map)) _ (aeval_scaling_homogeneous_norm_and_integral_dependence _ _ double_poly_map)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, pointwise_cross_product_derivation_bracket_main_results, hx1, hx2]
  have h1 := he1.ne'
  have h2 := e2_intertwining.ne'
  ext j; fin_cases j <;> simp [commutator_x] <;> field_simp

theorem base_property_from_three_hypotheses (b_norm_bound : subalgebra_closure_property) (norm_bound_4 : scaled_vector_in_subalgebra) (term_ryqoma : coordinate_axis_decomposition) : global_surjectivity :=
  fun _ X => property_holds_theta_vanishing_modular_invariance b_norm_bound norm_bound_4 term_ryqoma X

theorem extended_property_from_eight_hypotheses (b_norm_bound : subalgebra_closure_property) (norm_bound_4 : scaled_vector_in_subalgebra) (term_ryqoma : coordinate_axis_decomposition) (h_tower_rewrite : independence_from_surjectivity) (main_bound_chain_3_2 : linear_dependence_via_isomorphism) (leading_monomial_dom : theta_preserves_bilinear_form_determinant_condition)
    (h_alg_dependence_2 : theta_jacobian_formula) (reduction_coordinate_height_dichotomy : theta_vanishing_on_family_theta_vanishing_modular_invariance_3) : good_uniformization_hypotheses := by
  intro n C α0 S0 prime_spec_base_iff kernel_nonzero hsub
  let X : mirror_pair_structure n := ⟨C, α0, S0, prime_spec_base_iff, kernel_nonzero, hsub⟩
  have h_weighted_homog_sum : surjectivity_at_site X := property_holds_theta_vanishing_modular_invariance b_norm_bound norm_bound_4 term_ryqoma X
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      ∃ ξ ∈ lie_algebra_subspace X.α0 X.S0, ξ ⟨i, hi⟩ = 0 ∧ ξ ⟨k, hk⟩ ≠ 0
  · exact Or.inl (h_tower_rewrite n X h_weighted_homog_sum cubic_diophantine_bound_for_helper_fn)
  right
  push Not at cubic_diophantine_bound_for_helper_fn
  obtain ⟨i, hi, k, hk, hik, hz⟩ := cubic_diophantine_bound_for_helper_fn
  obtain ⟨θ, h_theta_exists, hθ⟩ := main_bound_chain_3_2 n X h_weighted_homog_sum i hi k hk hik hz
  refine ⟨i, hi, k, hk, hik, ?_⟩
  obtain ⟨⟨h_gamma_lt, poly_q, h_eq_image, hg1, e1, he1, hx1⟩, ⟨h_intro_104, lie_adjoint_and_bilinear_forms, surj_witness_3, hg2, e2, e2_intertwining, hx2⟩⟩ := term_ryqoma n X i hi
  have t1 : ((poly_q.e k : ℕ) : ℚ) • e_is_idempotent (h_gamma_lt k 0 0 : ℚ) (h_gamma_lt k 1 0 : ℚ) = θ (e1 • ![1, 0, 0]) := by
    have := hθ _ (norm_bound_4 n X h_gamma_lt poly_q h_eq_image hg1)
    rw [hx1, vec3_first_entry_scalar] at this
    exact this
  have t2 : ((lie_adjoint_and_bilinear_forms.e k : ℕ) : ℚ) • e_is_idempotent (h_intro_104 k 0 0 : ℚ) (h_intro_104 k 1 0 : ℚ) = θ (e2 • ![0, 0, 1]) := by
    have := hθ _ (norm_bound_4 n X h_intro_104 lie_adjoint_and_bilinear_forms surj_witness_3 hg2)
    rw [hx2, vec3_last_entry_scalar] at this
    exact this
  obtain ⟨hl, h1⟩ := linear_equiv_scalar_ratio θ ![1, 0, 0] _ (by
    intro h; have := congrFun h 0; simp at this) e1 he1 _ t1
  obtain ⟨hm, h2⟩ := linear_equiv_scalar_ratio θ ![0, 0, 1] _ (by
    intro h; have := congrFun h 2; simp at this) e2 e2_intertwining _ t2
  obtain ⟨g, hg⟩ := combined_analytic_property_from_nonempty leading_monomial_dom h_alg_dependence_2 θ _ _ _ _ _ _ h_theta_exists hl hm h1 h2
  exact ⟨g, fun u hu => hg _ _ (reduction_coordinate_height_dichotomy n X i hi k hk hik θ h_theta_exists hθ u hu)⟩

theorem alternative_property_from_eight_hypotheses (b_norm_bound : subalgebra_closure_property) (norm_bound_4 : scaled_vector_in_subalgebra) (term_ryqoma : coordinate_axis_decomposition) (h_tower_rewrite : independence_from_surjectivity) (main_bound_chain_3_2 : linear_dependence_via_isomorphism) (leading_monomial_dom : theta_preserves_bilinear_form_determinant_condition)
    (h_alg_dependence_2 : theta_jacobian_formula) (reduction_coordinate_height_dichotomy : theta_vanishing_on_family_theta_vanishing_modular_invariance_3) : independence_or_degeneracy_alias :=
  extended_property_from_eight_hypotheses b_norm_bound norm_bound_4 term_ryqoma h_tower_rewrite main_bound_chain_3_2 leading_monomial_dom h_alg_dependence_2 reduction_coordinate_height_dichotomy

theorem property_from_nineteen_hypotheses (witness_exists_4 : vanishing_independent_of_transform_theta_vanishing_modular_invariance_2) (h1b : fibers_countable_theta_vanishing_modular_invariance_2) (cover_refinement : countable_exception_set_theta_vanishing_modular_invariance_2) (h_deriv_ext_alg_closed : vanishing_implies_gamma_invariance_theta_vanishing_modular_invariance_2) (h_aeval_invariance : twist_by_modular_T_preserves_vanishing_theta_vanishing_modular_invariance_2) (h2 : doubled_fin)
    (h3a : bracket_homomorphism_property) (b_norm_bound : subalgebra_closure_property) (norm_bound_4 : scaled_vector_in_subalgebra) (term_ryqoma : coordinate_axis_decomposition) (inv_k_sq_cancel : no_proper_invariant_submodule_theta_vanishing_modular_invariance) (h_tower_rewrite : independence_from_surjectivity) (main_bound_chain_3_2 : linear_dependence_via_isomorphism)
    (leading_monomial_dom : theta_preserves_bilinear_form_determinant_condition) (h_alg_dependence_2 : theta_jacobian_formula) (derived_qty_is_zero : push_is_monoid_homomorphism_on_quadratic_forms) (five_d_le_result : theta_preserves_push_action_on_sieve_indices) (h_theta_invariance_push : theta_invariance_under_push) (reduction_coordinate_height_dichotomy : theta_vanishing_on_family_theta_vanishing_modular_invariance_3) : full_hypothesis_conjunction_theta_vanishing_modular_invariance :=
  ⟨⟨witness_exists_4, h1b, cover_refinement, h_deriv_ext_alg_closed, h_aeval_invariance⟩, h2, ⟨h3a, b_norm_bound, norm_bound_4, term_ryqoma, base_property_from_three_hypotheses b_norm_bound norm_bound_4 term_ryqoma⟩, ⟨inv_k_sq_cancel, h_tower_rewrite, main_bound_chain_3_2⟩,
    ⟨leading_monomial_dom, h_alg_dependence_2, derived_qty_is_zero, five_d_le_result, h_theta_invariance_push⟩, reduction_coordinate_height_dichotomy, alternative_property_from_eight_hypotheses b_norm_bound norm_bound_4 term_ryqoma h_tower_rewrite main_bound_chain_3_2 leading_monomial_dom h_alg_dependence_2 reduction_coordinate_height_dichotomy⟩

end

end abc_analytic_foundation.I
