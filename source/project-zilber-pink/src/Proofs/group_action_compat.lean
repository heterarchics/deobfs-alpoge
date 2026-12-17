import Proofs.group_action_invariance_2
import Proofs.growth_bound_predicates_2
import Proofs.bounded_conjugation_existence
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
open Matrix Complex almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix extract_row_from_torus toR omega_is_good int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J conjugate_tau period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (real_cast_bound_at_level)
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar symplectic_structure over_morphism_component_properties integrality_conditions_main section_data irreducibility_and_nonzero denominators_bounded_by)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T (determinant_mul_lie_lattice_entry_bounds inverse_representative_determinant_product toR_jacobian_eq up equiv_mod_iff_map_eq)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g B : ℕ} {q : ℚ} {l : sq_matrix D.n ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {x y v : vec_2 D.n ℝ} {γ : gl_int D.n}
theorem triple_hypothesis_group_action_compatibility (gamma_existence_2 : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.self_referential_property) (combine_tori : polynomial_bound_property_matrix_determinant_diophantine_approximation_2) (coefficient_true_branch : hypothesis_c_matrix_determinant_diophantine_approximation) : group_action_compatibility_property := fun n g q => by
  obtain ⟨c, opaque_existence_theorem⟩ := opaque_existence_theorem gamma_existence_2 combine_tori n g q
  obtain ⟨c₁, coefficient_true_branch⟩ := coefficient_true_branch n
  refine ⟨((2 * c₁ + 1 + 1) * c * 3 + 1 + 1 + 1 + 1) * ((n + (g + g) * (g + g) + 1) * ((g + g) * (g + g))),
    fun D l r τ B n1 s1 matrix_right_inverse h l1 N triangular_action_conditions => ?_⟩
  have fx : ∀ v, over_morphism_component_properties l *ᵥ v = v := fun v => by rw [l1, show over_morphism_component_properties 1 = 1 from coe_matrix_one, one_mulVec]
  have cm : ∀ γ, map_int_to_rat γ * l = l * map_int_to_rat γ := fun γ => by rw [l1, one_mul, mul_one]
  obtain ⟨y, hy, one_point_weighted_sum_probabilistic_independence_bounds, -⟩ := coefficient_true_branch D B n1 s1 matrix_right_inverse B l D.y₀ h.inv.1 h.inv.2.2.1 ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V, fx _⟩
  obtain ⟨m, V, R, z, opaque_existence_theorem⟩ := opaque_existence_theorem D l r τ B n1 s1 matrix_right_inverse h
  obtain ⟨⟨t, -, t2, -, opaque_implication_3⟩, opaque_existence_theorem⟩ := opaque_existence_theorem ((B + B + 2) ^ c₁)
  obtain ⟨P, -, hP, -⟩ := opaque_existence_theorem y hy one_point_weighted_sum_probabilistic_independence_bounds
  choose _ δ hδ using fun a : D.tag_of 3 => opaque_existence_theorem _ (action_preserves_lattice_coset_diophantine_bounded_representation a.2 (cm _) hy) (action_preserves_height_bound a.2 one_point_weighted_sum_probabilistic_independence_bounds)
  obtain ⟨ζ, Z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := h.exists_commute
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' Z)
  choose W w_of_EE_identity w_of_WEx_identity using f1
  have hs := (Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' Z)).finrank_le
  have zc : ∀ k, ζ * int_matrix_to_real_matrix_quadratic_form_bounds (W k) = int_matrix_to_real_matrix_quadratic_form_bounds (W k) * ζ := fun k => (Commute.span_left (by
    rintro _ ⟨A', a', rfl⟩
    exact (determinant_mul_lie_lattice_entry_bounds _ _).symm.trans ((congrArg int_matrix_to_real_matrix_quadratic_form_bounds ((total_scale A' a').2.2.1 _ (w_of_EE_identity k))).trans (determinant_mul_lie_lattice_entry_bounds _ _))) ζ integer_matrix_one).eq
  rw [← f2, ← funext w_of_WEx_identity] at integer_matrix_one
  clear w_of_WEx_identity f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' Z)) = s at hs W w_of_EE_identity integer_matrix_one zc
  let d : D.tag_of 3 → Option (Fin D.n ⊕ Fin s) → matrix_over g ℤ := fun a o => o.elim (of fun i j => (δ a).1 i j % N)
    fun u => (δ a).1 * u.elim (fun i => matrix_int_to_zmod R (a.1.1 *ᵥ P.1ᵀ i)) W * (δ a)⁻¹.1
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup (gl_int D.n), ∀ γ, γ ∈ Γ ↔ ∃ δ, (γ, δ) ∈ e7_structure h N := ⟨(e7_structure h N).map (MonoidHom.fst _ _), fun γ =>
    ⟨by rintro ⟨a, m, rfl⟩; exact ⟨a.2, m⟩, fun ⟨δ, m⟩ => ⟨_, m, rfl⟩⟩⟩
  have key : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ Γ := fun a b e => by
    let φ : D.tag_of 3 → matrix_over g ℝ →ₗ[ℝ] matrix_over g ℝ := fun a => LinearMap.mulRight ℝ (int_matrix_to_real_matrix_quadratic_form_bounds (δ a)⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (int_matrix_to_real_matrix_quadratic_form_bounds (δ a).1)
    have e1 : ∀ u : Fin D.n ⊕ Fin s, φ a (int_matrix_to_real_matrix_quadratic_form_bounds (u.elim (fun i => matrix_int_to_zmod R (a.1.1 *ᵥ P.1ᵀ i)) W)) =
        φ b (int_matrix_to_real_matrix_quadratic_form_bounds (u.elim (fun i => matrix_int_to_zmod R (b.1.1 *ᵥ P.1ᵀ i)) W)) := fun u => by
      have := congrArg int_matrix_to_real_matrix_quadratic_form_bounds (congrFun e (some u))
      simp only [d, Option.elim, determinant_mul_lie_lattice_entry_bounds] at this
      exact this
    have e2 : φ a ζ = φ b ζ := LinearMap.eqOn_span (by rintro _ ⟨k, rfl⟩; exact e1 (.inr k)) integer_matrix_one
    have g_inverse_lipschitz : ∀ x, φ a (continuous_linear_map_pi_proj r (multiplicative_action_instance a x)) = φ b (continuous_linear_map_pi_proj r (multiplicative_action_instance b x)) := fun x => by
      obtain ⟨c, rfl⟩ := vector_decomposition_by_partition P x
      simp only [multiplicative_action_instance, mulVec_sum, mulVec_smul, map_sum, map_smul, ← matrix_mul_cast_commutes]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (smul_right_injective _ (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne') ?_)
      simpa only [Sum.elim_inl, z.hR, map_smul] using e1 (.inl i)
    refine (hΓ _).2 ⟨(δ a)⁻¹ * δ b, mul_mem a.2 (inv_mem b.2), equiv_mod_iff_map_eq.2 ?_, cm _, fun x hx => ?_⟩
    · rw [← matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv (δ a), Submonoid.coe_mul, map_mul, map_mul, equiv_mod_iff_map_eq.1 (show matrix_quadratic_form_bounds.approx_mod_integer N (δ b).1 (δ a).1 from fun i j =>
        Int.ModEq.dvd (congrFun (congrFun (congrFun e none) i) j))]
    have f := action_preserves_lattice_coset_diophantine_bounded_representation a.2 (cm _) (action_preserves_lattice_coset_diophantine_bounded_representation (inv_mem b.2) (cm _) hx)
    have := g_inverse_lipschitz (multiplicative_action_instance b.1⁻¹ x)
    rw [← big_o_mul_of_big_o b.1, mul_inv_cancel, one_mem_class] at this
    rw [bounded_mul_F _ _ (reindexed_product_function h hx), ← (period_domain_axiom_holds_matrix_quadratic_form_bounds g).2.1 (matrix_quadratic_form_bounds.torus_fourier_theta_series.integral_conj_preserves_set_and_commutation helper_lemma (δ a) (reindexed_product_function h f)).1 (matrix_quadratic_form_bounds.torus_fourier_theta_series.integral_conj_preserves_set_and_commutation helper_lemma (δ b) (reindexed_product_function h hx)).1 (by
      rw [matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.equivariance_of_embedding helper_lemma _ (reindexed_product_function h f), matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.equivariance_of_embedding helper_lemma _ (reindexed_product_function h hx), (power_p_minus_one_in_closure _ f).2, (power_p_minus_one_in_closure _ hx).2]
      change φ a _ = φ b _
      rw [map_add, map_add, map_smul, map_smul, e2, rho_linear_map_apply, rho_linear_map_apply, this]), ← bounded_mul_F _ _ (reindexed_product_function h f), inv_mul_cancel, one_weight_support_and_adic_conditions, big_o_mul_of_big_o]
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := property_R_monotone_with_params (ι := Option (Fin D.n ⊕ Fin s) × fin_g_coproduct g × fin_g_coproduct g) _ _ (((B + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 + N)
    (fun a i => d a i.1 i.2.1 i.2.2) (fun a => by
    have f := action_preserves_lattice_coset_diophantine_bounded_representation a.2 (cm _) hy
    push_cast at t t2 opaque_implication_3 hP hδ ⊢
    generalize ((B : ℝ) + (B + B + 2) ^ c₁ + 2) ^ c = T at t t2 opaque_implication_3 hP hδ
    rintro ⟨_ | u, i, j⟩
    · exact le_add_of_nonneg_of_le (by positivity) (by
        exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ (by omega))).trans_le (Int.emod_lt_of_pos _ (by omega)).le)
    have k : ∀ A, anti_commutes_with_J (int_matrix_to_real_matrix_quadratic_form_bounds A) → trace_JAJA (cast_to_complex (τ (multiplicative_action_instance a y))) (int_matrix_to_real_matrix_quadratic_form_bounds A) ≤ T ^ 5 → |(((δ a).1 * A * (δ a)⁻¹.1) i j : ℝ)| ≤ T ^ 3 + N :=
      fun A s k => le_add_of_le_of_nonneg (abs_bound_from_square t (by
        have := (hδ a).hA _ s i j
        rw [← determinant_mul_lie_lattice_entry_bounds, ← determinant_mul_lie_lattice_entry_bounds] at this
        exact this.trans ((mul_le_mul_of_nonneg_left k (by positivity)).trans_eq (by ring)))) N.cast_nonneg
    obtain i | i := u
    · obtain ⟨bound_iterated, k_leq_R_bound⟩ := z.trace_JAJA h f (fx (int_to_real_matrix_map (a.1.1 *ᵥ P.1ᵀ i)))
      rw [show evaluation_norm_bound D (multiplicative_action_instance a y) (int_to_real_matrix_map (a.1.1 *ᵥ P.1ᵀ i)) = evaluation_norm_bound D y (int_to_real_matrix_map (P.1ᵀ i)) by rw [matrix_mul_cast_commutes]; exact distance_invariant_under_action_diophantine_bounded_representation a.2 y _] at k_leq_R_bound
      exact k _ bound_iterated (k_leq_R_bound.trans ((product_bound_by_power_diophantine_bounded_representation t (opaque_implication_3.trans_eq (pow_one T).symm) (product_bound_by_power_diophantine_bounded_representation t (pow_le_pow_left₀ (Nat.cast_nonneg _) t2 2)
        ((hP i).trans_eq (pow_one T).symm) (bounded_pairwise_distance hy.1 _)) (mul_nonneg (sq_nonneg _) (bounded_pairwise_distance hy.1 _))).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))))
    · have bound_iterated := integrality_iff_after_embedding.2 (total_scale _ (w_of_EE_identity i)).2.1
      refine k _ bound_iterated ((trace_JAJA_eq_integer (reindexed_product_function h f) bound_iterated ?_).trans_le (le_trans (by exact_mod_cast (total_scale _ (w_of_EE_identity i)).1)
        (le_trans (a := (B : ℝ)) (by linarith) (le_self_pow₀ (one_le_two.trans t) (by omega)))))
      rw [(power_p_minus_one_in_closure _ f).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (total_scale _ (w_of_EE_identity i)).2.2.2 _ f.2, zc])
    fun a b e => key a b (funext fun o => Matrix.ext fun i j => congrFun e (o, i, j))
  replace inv_gamma_mul_eq_one := inv_gamma_mul_eq_one.trans (rational_num_bound B N c c₁ (m := (n + (g + g) * (g + g) + 1) * ((g + g) * (g + g))) (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_sum, Fintype.card_fin] at hs
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    exact Nat.mul_le_mul_right _ (by omega)))
  generalize (B + N + 2) ^ _ = Y at inv_gamma_mul_eq_one ⊢
  exact ⟨Γ, ⟨fun γ m => ((hΓ γ).1 m).elim fun _ k => k.1, i_two_ge_one, inv_gamma_mul_eq_one⟩, fun γ m => ((hΓ γ).1 m).imp fun _ k =>
    ⟨k.2.1, fun y hy => k.2.2.2 y ⟨hy, fx y⟩⟩⟩
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
