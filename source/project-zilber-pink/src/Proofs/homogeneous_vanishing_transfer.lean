import Proofs.conjugation_entry_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B.analytic_root_selection
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex neg_j_times_tau int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open approximation_growth_bounds (E Le)
open W (symplectic_structure over_morphism_component_properties)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T (determinant_mul_lie_lattice_entry_bounds inverse_representative_determinant_product equiv_mod_iff_map_eq)

theorem witt_ideal (existence_bound_nat_param : matrix_quadratic_form_bounds.transform_inverse_bound) (iterated_ack_right_bound : matrix_quadratic_form_bounds.matrix_set_entry_bound) : lie_ideal_nerette_bound := fun D g r τ B q N R Λ ⟨b, submatrix_2, y, hy, yR⟩ h gamma_existence_2 seq_E6_toM real_span_of_B rat_matrix_to_real_matrix triangular_action_conditions K_analytic_subring h_witt_ideal_2 hΛ => by
  have fx : ∀ v, over_morphism_component_properties (1 : sq_matrix D.n ℚ) *ᵥ v = v := fun v => by rw [show over_morphism_component_properties 1 = 1 from coe_matrix_one, one_mulVec]
  have property_N : ∀ a : D.tag_of 1, preserves_structure D.L D.y₀ a.1 := fun a => (((field_property_instance D 1).1 _).1 a.2).1
  have embed_single_coord : ∀ (a : D.tag_of 1) x, x ∈ D.X → multiplicative_action_instance a.1 x ∈ symplectic_structure D (over_morphism_component_properties 1) := fun a x m => ⟨(property_N a).2.le ⟨x, m, rfl⟩, fx _⟩
  obtain ⟨m, V, S, z, hm⟩ := level_c_preservation h
  choose δ hδ using fun a : D.tag_of 1 => property_C_monotone existence_bound_nat_param iterated_ack_right_bound b gamma_existence_2 seq_E6_toM _ (reindexed_product_function h (embed_single_coord a y hy))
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
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_sum, Fintype.card_fin] at hs
  have hP := lift_mul_invariance submatrix_2 yR
  generalize (1 : gl_int D.n) = P at hP
  have m0 := Nat.cast_ne_zero (R := ℝ).2 z.m0.ne'
  let A : D.tag_of 1 → Fin D.n ⊕ Fin s → matrix_over g ℤ := fun a u => u.elim (fun i => matrix_int_to_zmod S (a.1.1 *ᵥ P.1ᵀ i)) W
  let d : D.tag_of 1 → Option (Fin D.n ⊕ Fin s) → matrix_over g ℤ := fun a o => o.elim (of fun i j => (δ a).1 i j % N)
    fun u => (δ a).1 * A a u * (δ a)⁻¹.1
  have key : ∀ a b, d a = d b → (∀ i j, a.1.1 i j % 3 = b.1.1 i j % 3) → a.1 * b.1⁻¹ ∈ Λ := fun a b e e' => by
    let φ : D.tag_of 1 → matrix_over g ℝ →ₗ[ℝ] matrix_over g ℝ := fun a => LinearMap.mulRight ℝ (int_matrix_to_real_matrix_quadratic_form_bounds (δ a)⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (int_matrix_to_real_matrix_quadratic_form_bounds (δ a).1)
    have e1 : ∀ u : Fin D.n ⊕ Fin s, φ a (int_matrix_to_real_matrix_quadratic_form_bounds (A a u)) = φ b (int_matrix_to_real_matrix_quadratic_form_bounds (A b u)) := fun u => by
      have := congrArg int_matrix_to_real_matrix_quadratic_form_bounds (congrFun e (some u))
      simp only [d, Option.elim, determinant_mul_lie_lattice_entry_bounds] at this
      exact this
    have e2 : φ a ζ = φ b ζ := LinearMap.eqOn_span (by rintro _ ⟨k, rfl⟩; exact e1 (.inr k)) integer_matrix_one
    have g_inverse_lipschitz : ∀ x, φ a (continuous_linear_map_pi_proj r (multiplicative_action_instance a x)) = φ b (continuous_linear_map_pi_proj r (multiplicative_action_instance b x)) := fun x => by
      obtain ⟨c, rfl⟩ := vector_decomposition_by_partition P x
      simp only [multiplicative_action_instance, mulVec_sum, mulVec_smul, map_sum, map_smul, ← matrix_mul_cast_commutes]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (smul_right_injective _ m0 ?_)
      simpa only [A, Sum.elim_inl, z.hR, map_smul] using e1 (.inl i)
    refine hΛ _ ((δ a)⁻¹ * δ b) (equiv_mod_iff_map_eq.2 ?_) ⟨((field_property_instance D 3).1 _).2 ⟨property_N (a * b⁻¹), fun i j => ?_⟩, fun x hx => ?_⟩
    · rw [← matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv (δ a), Submonoid.coe_mul, map_mul, map_mul, equiv_mod_iff_map_eq.1 (show matrix_quadratic_form_bounds.approx_mod_integer N (δ b).1 (δ a).1 from fun i j =>
        Int.ModEq.dvd (congrFun (congrFun (congrFun e none) i) j))]
    · rw [Units.val_mul, ← Units.mul_inv b.1, ← sub_mul, mul_apply]
      exact Finset.dvd_sum fun k _ => (Int.ModEq.dvd (e' i k).symm).mul_right _
    have f : multiplicative_action_instance a.1 (multiplicative_action_instance b.1⁻¹ x) ∈ symplectic_structure D (over_morphism_component_properties 1) := embed_single_coord a _ (embed_single_coord b⁻¹ x hx).1
    have hx : x ∈ symplectic_structure D (over_morphism_component_properties 1) := ⟨hx, fx x⟩
    have := g_inverse_lipschitz (multiplicative_action_instance b.1⁻¹ x)
    rw [← big_o_mul_of_big_o b.1, mul_inv_cancel, one_mem_class] at this
    rw [bounded_mul_F _ _ (reindexed_product_function h hx), ← (period_domain_axiom_holds_matrix_quadratic_form_bounds g).2.1 (matrix_quadratic_form_bounds.torus_fourier_theta_series.integral_conj_preserves_set_and_commutation helper_lemma (δ a) (reindexed_product_function h f)).1 (matrix_quadratic_form_bounds.torus_fourier_theta_series.integral_conj_preserves_set_and_commutation helper_lemma (δ b) (reindexed_product_function h hx)).1 (by
      rw [matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.equivariance_of_embedding helper_lemma _ (reindexed_product_function h f), matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.equivariance_of_embedding helper_lemma _ (reindexed_product_function h hx), (power_p_minus_one_in_closure _ f).2, (power_p_minus_one_in_closure _ hx).2]
      change φ a _ = φ b _
      rw [map_add, map_add, map_smul, map_smul, e2, rho_linear_map_apply, rho_linear_map_apply, this]), ← bounded_mul_F _ _ (reindexed_product_function h f), inv_mul_cancel, one_weight_support_and_adic_conditions, big_o_mul_of_big_o]
  have valuation_bounded_by_prime_power : 3 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ν = (B + q) * (m ^ 2 * (R ^ 5 * (1 + 2 * R ^ 7))) + R := ⟨_, rfl⟩
  have nu_nonzero_parabolic := (Nat.le_add_right _ R).trans hν.ge
  have h_intro_assumption_4 := (Nat.le_add_left R _).trans hν.ge
  have sp : ∀ (a : D.tag_of 1) x, (m : ℝ) • continuous_linear_map_pi_proj r x ∈ Submodule.span ℝ (Set.range fun u => int_matrix_to_real_matrix_quadratic_form_bounds (A a u)) := fun a x => by
    obtain ⟨c, e⟩ := vector_decomposition_by_partition P (multiplicative_action_instance a.1⁻¹ x)
    replace e := congrArg (multiplicative_action_instance a.1) e
    rw [← big_o_mul_of_big_o, mul_inv_cancel, one_mem_class] at e
    rw [e]
    simp only [multiplicative_action_instance, mulVec_sum, mulVec_smul, map_sum, map_smul, ← matrix_mul_cast_commutes, Finset.smul_sum]
    exact sum_mem fun k _ => by
      rw [smul_comm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl k, z.hR _⟩)
  have sz : ∀ a u i j, |(((δ a).1 * A a u * (δ a)⁻¹.1) i j : ℝ)| ≤ E 7 R * ν := fun a => hδ a _ (A a) ν
    (Nat.cast_pos.2 (by omega)) fun u => by
      have f := embed_single_coord a y hy
      obtain i | i := u
      · obtain ⟨bound_iterated, k_leq_R_bound⟩ := z.trace_JAJA h f (fx (matrix_determinant_diophantine_approximation.int_to_real_matrix_map (a.1.1 *ᵥ P.1ᵀ i)))
        rw [show evaluation_norm_bound D (multiplicative_action_instance a y) (matrix_determinant_diophantine_approximation.int_to_real_matrix_map (a.1.1 *ᵥ P.1ᵀ i)) = evaluation_norm_bound D y (matrix_determinant_diophantine_approximation.int_to_real_matrix_map (P.1ᵀ i)) by
          rw [matrix_mul_cast_commutes]; exact almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A.Is.evaluation_norm_bound (m := D.mem) (m' := D.mem) ⟨(gl_int_to_matrix_R_inv a.1).1, ad_int_equivariance (property_N a)⟩ y _, Rat.cast_natCast] at k_leq_R_bound
        refine ⟨bound_iterated, k_leq_R_bound.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hP i) (sq_nonneg _)) (by positivity)).trans
          (by exact_mod_cast nu_nonzero_parabolic)), ?_⟩
        show _ * int_matrix_to_real_matrix_quadratic_form_bounds (matrix_int_to_zmod S _) * _ ∈ _
        rw [z.hR, mul_smul_comm, smul_mul_assoc, eval_shift_hom h fx f]
        exact sp a _
      · have bound_iterated := integrality_iff_after_embedding.2 (total_scale _ (w_of_EE_identity i)).2.1
        have c : cast_to_complex (τ (multiplicative_action_instance a y)) * int_matrix_to_real_matrix_quadratic_form_bounds (W i) = int_matrix_to_real_matrix_quadratic_form_bounds (W i) * cast_to_complex (τ (multiplicative_action_instance a y)) := by
          rw [(power_p_minus_one_in_closure _ f).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (total_scale _ (w_of_EE_identity i)).2.2.2 _ f.2, zc]
        refine ⟨bound_iterated, (trace_JAJA_eq_integer (reindexed_product_function h f) bound_iterated c).trans_le (by exact_mod_cast (total_scale _ (w_of_EE_identity i)).1.trans (Nat.cast_le.2 (real_span_of_B.trans h_intro_assumption_4))), ?_⟩
        show _ * int_matrix_to_real_matrix_quadratic_form_bounds (W i) * _ ∈ _
        rw [c, mul_assoc, ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 _ (reindexed_product_function h f)).1, mul_neg_one]
        exact neg_mem (Submodule.subset_span ⟨.inr i, rfl⟩)
  have product_height : ∀ (x : ℤ) (k : ℕ), 0 < k → k ≤ R → |((x % k : ℤ) : ℝ)| ≤ (E 7 R * ν + R : ℕ) := fun x k kappa_injective matrix_right_inverse => by
    exact_mod_cast (abs_of_nonneg (Int.emod_nonneg x (by omega))).trans_le ((Int.emod_lt_of_pos x (by omega)).le.trans
      (Nat.cast_le.2 (matrix_right_inverse.trans (Nat.le_add_left R (E 7 R * ν)))))
  obtain ⟨T, t1, t2⟩ := bounded_coset_covering (ι := (Option (Fin D.n ⊕ Fin s) × fin_g_coproduct g × fin_g_coproduct g) ⊕ Fin D.n × Fin D.n) Λ (D.tag_of 1) (E 7 R * ν + R)
    (fun a => Sum.elim (fun i => d a i.1 i.2.1 i.2.2) fun i => a.1.1 i.1 i.2 % 3) (fun a => by
      rintro (⟨_ | u, i, j⟩ | ⟨i, j⟩)
      · exact product_height _ N triangular_action_conditions K_analytic_subring
      · exact (sz a u i j).trans (by exact_mod_cast Nat.le_add_right _ _)
      · exact product_height _ 3 three_pos valuation_bounded_by_prime_power)
    fun a b e => key a b (funext fun o => Matrix.ext fun i j => congrFun e (.inl (o, i, j))) fun i j => congrFun e (.inr (i, j))
  refine ⟨h_witt_ideal_2, T, t1.trans (approximation_growth_bounds.up (j := 8) ?_), fun γ a => t2 γ (((field_property_instance D 1).1 γ).2 ⟨a, fun i j => by simp⟩)⟩
  have n1 := submatrix_2.1
  have m1 : m ≤ E 7 R := approximation_growth_bounds.up (hm.trans (approximation_growth_bounds.le_one_of_le_enum b (Le.pow (.le_of_le_R real_span_of_B) (Le.add (.le_of_le_R n1) .rational_num_bound))))
  have s1 : s ≤ E 7 R := approximation_growth_bounds.up (hs.trans (approximation_growth_bounds.le_one_of_le_enum b (Le.mul (Le.add (.le_of_le_R seq_E6_toM) (.le_of_le_R seq_E6_toM)) (Le.add (.le_of_le_R seq_E6_toM) (.le_of_le_R seq_E6_toM)))))
  have a1 := approximation_growth_bounds.le_R_implies_le_E 7 n1
  have a2 := approximation_growth_bounds.le_R_implies_le_E 7 seq_E6_toM
  have a3 := approximation_growth_bounds.le_R_implies_le_E 7 real_span_of_B
  have a_le_t_minus_invR_times_J_with_Q := approximation_growth_bounds.le_R_implies_le_E 7 rat_matrix_to_real_matrix
  have ackermann_bound_by_A := approximation_growth_bounds.E_geq_R_monotone_lower_bound 7 R
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_option, hν]
  refine approximation_growth_bounds.approximate_function b ?_
  generalize E 7 R = X at m1 s1 a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A ⊢
  have iterate_ack_four_le_ack_six := le_refl X
  repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (apply Le.self_2; decide) | apply Le.add | apply Le.mul | apply Le.pow

end fast_growing_bounds_algebraic.B.analytic_root_selection
