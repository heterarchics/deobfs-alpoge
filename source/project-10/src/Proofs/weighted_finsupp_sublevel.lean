import Proofs.multivar_poly_endomorphism

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

namespace weighted_finsupp_index_management

section deg
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

omit [Fact p.Prime] in
theorem weight_function_support_dependent {ω ω' : ι → ℝ} {a : grid_index_type dep} (h : ∀ v ∈ a.support, ω v.1.1 = ω' v.1.1) :
    dual_vector_sum_formula p ω a = dual_vector_sum_formula p ω' a := by
  simp only [dual_vector_sum_formula, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v boolean_component_weight => by rw [h v boolean_component_weight]

omit [Fact p.Prime] in
theorem weight_function_zero_is_zero (a : grid_index_type dep) : dual_vector_sum_formula p (0 : ι → ℝ) a = 0 := by
  simp [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum]

theorem monomial_in_weighted_sublevel_set {K : Type} [Field K] (ω : ι → ℝ) (a : grid_index_type dep) {γ : ℝ} (h : dual_vector_sum_formula p ω a ≤ γ) :
    (monomial a (1 : K) : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ :=
  mem_closed_sublevel_iff.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]; exact h

theorem weighted_sublevel_set_monotone {K : Type} [Field K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : computable_with_exp_bound K dep}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h
end deg

def extend_index_to_fin7 {r m : ℕ} (w : tree_node_tree_pullback_submodule (ring_dim_constant r m)) : tree_node_tree_pullback_submodule (fun _ : Fin 7 => m + 1) :=
  ⟨(if w.1.1 = index_type_convenience.index_three then 1 else 0, w.1.2), w.2⟩

theorem weight_preserved_under_index_extension (p : ℕ) {r m : ℕ} (A : grid_index_type (ring_dim_constant r m)) :
    dual_vector_sum_formula p (1 : Fin 7 → ℝ) (Finsupp.mapDomain extend_index_to_fin7 A) = dual_vector_sum_formula p (1 : index_type_convenience r → ℝ) A := by
  simp only [dual_vector_sum_formula, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index]
  · rfl
  · intro b; simp
  · intro b m1 double_poly_map; exact add_smul _ _ _

def weighted_finsupp_sum_def (p r m : ℕ) : grid_index_type (ring_dim_constant r m) :=
  ∑ v : Fin 3, ∑ j : Fin (r ^ 2 + 1), Finsupp.single (variable_embedding_weight_bound_inductive_estimates (index_type_convenience.u v j)) ((ex r j - 1) * p ^ m)

theorem index_injection_injective {r m : ℕ} {v v' : Fin 3} {j j' : Fin (r ^ 2 + 1)} :
    (variable_embedding_weight_bound_inductive_estimates (m := m) (index_type_convenience.u v' j') : tree_node_tree_pullback_submodule (ring_dim_constant r m)) = variable_embedding_weight_bound_inductive_estimates (index_type_convenience.u v j) ↔ v' = v ∧ j' = j := by
  constructor
  · intro h
    have := congrArg (fun w : tree_node_tree_pullback_submodule (ring_dim_constant r m) => w.1.1) h
    simpa [variable_embedding_weight_bound_inductive_estimates] using this
  · rintro ⟨rfl, rfl⟩; rfl

theorem weighted_finsupp_coefficient_at_index (p : ℕ) {r m : ℕ} (v : Fin 3) (j : Fin (r ^ 2 + 1)) :
    weighted_finsupp_sum_def p r m (variable_embedding_weight_bound_inductive_estimates (index_type_convenience.u v j)) = (ex r j - 1) * p ^ m := by
  simp [weighted_finsupp_sum_def, Finsupp.finsetSum_apply, Finsupp.single_apply, index_injection_injective, ite_and]

theorem weighted_finsupp_zero_off_support (p : ℕ) {r m : ℕ} (w : tree_node_tree_pullback_submodule (ring_dim_constant r m)) (hw : ∀ v j, variable_embedding_weight_bound_inductive_estimates (index_type_convenience.u v j) ≠ w) :
    weighted_finsupp_sum_def p r m w = 0 := by
  simp [weighted_finsupp_sum_def, Finsupp.finsetSum_apply, Finsupp.single_apply, hw]

theorem polynomial_maps_to_monomial_of_weighted_finsupp (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) :
    map_stab p (ring_dim_constant r m) K (map (Int.castRingHom K) (power_param r)) = monomial (weighted_finsupp_sum_def p r m) 1 := by
  simp only [weighted_finsupp_sum_def, monomial_sum_one, ← X_pow_eq_monomial, power_param, map_prod, map_pow, map_X]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [map_stab, aeval_X, teichm_ller_lift, WittVector.coeff_mk, ring_dim_constant, Nat.add_sub_cancel, dif_pos (Nat.succ_pos m)]
  rw [← pow_mul, mul_comm]
  rfl

end weighted_finsupp_index_management

open weighted_finsupp_index_management in
theorem span_membership_base_case : span_membership_prop := by
  intro hR h_intro_52 p _ r s l m k Q hr hl hk h_q_plus_one_bound h_morphism_eval_2 morphism_evaluation_at_points
  obtain ⟨h1, h2, h3, h4, h5⟩ := h_intro_52 p r m hr
  set D1 : ℝ := ((2 * spectral_decomposition_core m * (l + s) : ℕ) : ℝ) with hD1
  set quaternion_complex_linear_matrix : ℕ := spectral_decomposition_core m * (l - (2 * s + 1)) with h_complex_linear_matrix
  have norm_inv_two_real_le_one : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have he0 : (r : ℝ) + 2 ≤ 6 * (r : ℝ) ^ 4 := by
    have h_g3_fixed : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have h_a4_ne_zero : (r : ℝ) ^ 4 = r * r ^ 3 := by ring
    nlinarith
  have hD0 : (0 : ℝ) ≤ D1 := Nat.cast_nonneg _
  have h_min_spec : (quaternion_complex_linear_matrix : ℝ) ≤ D1 := by
    rw [hD1]
    exact_mod_cast (show quaternion_complex_linear_matrix ≤ 2 * spectral_decomposition_core m * (l + s) by
      calc quaternion_complex_linear_matrix ≤ spectral_decomposition_core m * (2 * (l + s)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * spectral_decomposition_core m * (l + s) := by ring)
  have h_log_le_sub_one : ((helper_expr_b r s l m : ℕ) : ℝ) = 3 * (6 * (r : ℝ) ^ 4) * D1 := by
    rw [hD1]; simp only [helper_expr_b]; push_cast; ring
  have degree_le_x : ((helper_expr_b r s l m : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  have hx : ((((r + 1) * (2 * spectral_decomposition_core m * (l + s)) : ℕ) : ℝ)) = ((r : ℝ) + 1) * D1 := by
    rw [hD1]; push_cast; ring
  have from_membership : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold helper_expr_b
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)))
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (by unfold spectral_decomposition_core; positivity)) (by omega))
  have valuation_subring_matrix_transfer : ((r : ℝ) + 2) * D1 ≤ 6 * (r : ℝ) ^ 4 * D1 := mul_le_mul_of_nonneg_right he0 hD0
  have ball_in_set : 0 ≤ (r : ℝ) * D1 := mul_nonneg (Nat.cast_nonneg _) hD0
  have house_one_le_one_house_function_and_theta_polynomials : ∀ l' : index_type_convenience r, (0 : ℝ) ≤ (1 : index_type_convenience r → ℝ) l' := fun _ => by simp
  have hfix : ∀ b : grid_index_type (ring_dim_constant r m), (∀ w ∈ b.support, w.1.1 ∉ ({index_type_convenience.opaque_zero_le_t_minus_invR_times_J, index_type_convenience.index_three} : Finset (index_type_convenience r))) →
      minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial b 1) = monomial b 1 := by
    intro b hb
    rw [aeval_unique (minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m), aeval_monomial, monomial_eq, map_one, C_1, one_mul,
      one_mul]
    refine Finsupp.prod_congr fun w hw => ?_
    have hy := hb _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact congrArg (· ^ b w) (h3 w.1.1 w.1.2 w.2 hy.1 hy.2)
  have hab : (index_type_convenience.opaque_zero_le_t_minus_invR_times_J : index_type_convenience r) ≠ index_type_convenience.index_three := by simp [index_type_convenience.opaque_zero_le_t_minus_invR_times_J, index_type_convenience.index_three]
  have key : ∀ a ∈ (plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m Q).support,
      minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial a 1) ∈
        (Submodule.span (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {variable_to_truncated_witt_vector p _ r m index_type_convenience.teichmuller_product ^ quaternion_complex_linear_matrix} ⊔
          submodule_single p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k) * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) _ 1 (helper_expr_b r s l m) := by
    intro a ha
    obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := h5 _ _ Q hD0 h_q_plus_one_bound h_morphism_eval_2
    have h_mem_sublevel_2 := mem_closed_sublevel_iff.1 hs1 a ha
    have h_mem_sublevel := mem_closed_sublevel_iff.1 pfaffian_as_determinant_of_submatrix a ha
    rw [hx] at h_mem_sublevel_2
    obtain ⟨A, hA⟩ : ∃ A, A = a.filter (fun w => w.1.1 ∈ ({index_type_convenience.opaque_zero_le_t_minus_invR_times_J, index_type_convenience.index_three} : Finset (index_type_convenience r))) := ⟨_, rfl⟩
    obtain ⟨R, r_def⟩ : ∃ R, R = a.filter (fun w => ¬ w.1.1 ∈ ({index_type_convenience.opaque_zero_le_t_minus_invR_times_J, index_type_convenience.index_three} : Finset (index_type_convenience r))) := ⟨_, rfl⟩
    have filter_pos_neg_decomp : A + R = a := by rw [hA, r_def]; exact Finsupp.filter_pos_add_filter_neg a _
    have h_support_basis : ∀ w ∈ A.support, w.1.1 ∈ ({index_type_convenience.opaque_zero_le_t_minus_invR_times_J, index_type_convenience.index_three} : Finset (index_type_convenience r)) := by
      intro w hw; rw [hA, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have support_subset_x : ∀ w ∈ R.support, w.1.1 ∉ ({index_type_convenience.opaque_zero_le_t_minus_invR_times_J, index_type_convenience.index_three} : Finset (index_type_convenience r)) := by
      intro w hw; rw [r_def, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have h_pairing_eq_indicator : dual_vector_sum_formula p 1 A = dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions {index_type_convenience.opaque_zero_le_t_minus_invR_times_J, index_type_convenience.index_three}) a := by
      rw [← filter_pos_neg_decomp, weighted_sum_additive_in_finsupp, weight_function_support_dependent (ω' := 0) (a := R) (fun w hw => by simp [indicator_function_graded_ideal_witt_constructions, support_subset_x w hw]),
        weight_function_zero_is_zero, add_zero]
      exact weight_function_support_dependent fun w hw => by simp [indicator_function_graded_ideal_witt_constructions, h_support_basis w hw]
    have singletons_iInf : dual_vector_sum_formula p 1 a = dual_vector_sum_formula p 1 A + dual_vector_sum_formula p 1 R := by rw [← filter_pos_neg_decomp, weighted_sum_additive_in_finsupp]
    have h_fixed_in_group : 0 ≤ dual_vector_sum_formula p 1 A := weighted_sum_nonneg_graded_ideal_witt_constructions house_one_le_one_house_function_and_theta_polynomials A
    have pairing_nonneg_3 : 0 ≤ dual_vector_sum_formula p 1 R := weighted_sum_nonneg_graded_ideal_witt_constructions house_one_le_one_house_function_and_theta_polynomials R
    have h_val_nonneg : dual_vector_sum_formula p 1 A ≤ D1 := h_pairing_eq_indicator ▸ h_mem_sublevel
    have hsplit : minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial a 1) =
        minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial A 1) * monomial R 1 := by
      have : (monomial a (1 : entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ring_dim_constant r m)) =
          monomial A 1 * monomial R 1 := by rw [monomial_mul, one_mul, filter_pos_neg_decomp]
      rw [this, map_mul, hfix R support_subset_x]
    have h_minus_endo_mem : minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial A 1) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (6 * r ^ 4 * dual_vector_sum_formula p 1 A) :=
      h4 _ _ h_fixed_in_group (monomial_in_weighted_sublevel_set _ _ le_rfl)
    have eval_valuation_bound : ev (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin 7 => m + 1) (eval_rel_single p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m)
        (monomial (Finsupp.mapDomain extend_index_to_fin7 A) 1) = minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial A 1) := by
      rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_mapDomain_index,
        aeval_unique (minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m), aeval_monomial, map_one, one_mul]
      · refine Finsupp.prod_congr fun w hw => ?_
        have hy := h_support_basis _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        show ((eval_rel_single p _ r m (extend_index_to_fin7 w).1.1).coeff w.1.2) ^ A w = minus_endomorphism p _ r m (X w) ^ A w
        rcases hy with hy | hy
        · have exists_lift_with_decomposition : w = (⟨(index_type_convenience.opaque_zero_le_t_minus_invR_times_J, w.1.2), w.2⟩ : tree_node_tree_pullback_submodule (ring_dim_constant r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).1
          rw [← exists_lift_with_decomposition] at e
          rw [e]
          simp only [extend_index_to_fin7, hy, if_neg hab]
        · have exists_lift_with_decomposition : w = (⟨(index_type_convenience.index_three, w.1.2), w.2⟩ : tree_node_tree_pullback_submodule (ring_dim_constant r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).2
          rw [← exists_lift_with_decomposition] at e
          rw [e]
          simp only [extend_index_to_fin7, hy, if_true]
      · intro b; simp
      · intro b m1 double_poly_map; exact pow_add _ _ _

    rcases morphism_evaluation_at_points a ha with hz | hz
    ·
      have hmem : minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial A 1) ∈ submodule_single p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k := by
        rw [← eval_valuation_bound]
        unfold submodule_single evaluation_submodule_bounded_height_framework
        refine Submodule.mem_map.2 ⟨monomial (Finsupp.mapDomain extend_index_to_fin7 A) 1, Submodule.mem_inf.2 ⟨?_, ?_⟩, rfl⟩
        · exact mem_closed_superlevel_iff.2 fun b hb => by
            rw [Finset.mem_singleton.1 (support_monomial_subset hb), weight_preserved_under_index_extension, h_pairing_eq_indicator]; exact hz
        · refine monomial_in_weighted_sublevel_set _ _ ?_
          rw [weight_preserved_under_index_extension]
          linarith
      rw [hsplit]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_right hmem) (monomial_in_weighted_sublevel_set _ _ ?_)
      linarith
    ·
      obtain ⟨g, g_def⟩ : ∃ g, g = map_stab p (ring_dim_constant r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _) (power_param r)) :=
        ⟨_, rfl⟩
      have hle : quaternion_complex_linear_matrix • weighted_finsupp_sum_def p r m ≤ R := by
        refine Finsupp.le_def.2 fun w => ?_
        rw [Finsupp.smul_apply, smul_eq_mul]
        by_cases hw : ∃ v j, variable_embedding_weight_bound_inductive_estimates (index_type_convenience.u v j) = w
        · obtain ⟨v, j, rfl⟩ := hw
          rw [weighted_finsupp_coefficient_at_index, r_def, Finsupp.filter_apply, if_pos (by simp [variable_embedding_weight_bound_inductive_estimates])]
          by_cases he : 2 ≤ ex r j
          · calc quaternion_complex_linear_matrix * ((ex r j - 1) * p ^ m) = (ex r j - 1) * quaternion_complex_linear_matrix * p ^ m := by ring
              _ ≤ _ := hz v j he
          · have : ex r j - 1 = 0 := by omega
            simp [this]
        · push_neg at hw
          rw [weighted_finsupp_zero_off_support p w hw, mul_zero]
          exact Nat.zero_le _
      obtain ⟨R', hR'⟩ : ∃ R', R' = R - quaternion_complex_linear_matrix • weighted_finsupp_sum_def p r m := ⟨_, rfl⟩
      have h_parity_sum : quaternion_complex_linear_matrix • weighted_finsupp_sum_def p r m + R' = R := by rw [hR']; exact add_tsub_cancel_of_le hle
      have h_monomial_eq : (monomial R (1 : entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ring_dim_constant r m)) =
          g ^ quaternion_complex_linear_matrix * monomial R' 1 := by
        rw [g_def, polynomial_maps_to_monomial_of_weighted_finsupp, monomial_pow, one_pow, monomial_mul, one_mul, h_parity_sum]
      have derivative_of_twist_at_zero : dual_vector_sum_formula p 1 R = quaternion_complex_linear_matrix * dual_vector_sum_formula p 1 (weighted_finsupp_sum_def p r m) + dual_vector_sum_formula p 1 R' := by
        rw [← h_parity_sum, weighted_sum_additive_in_finsupp]
        simp only [dual_vector_sum_formula, map_nsmul, nsmul_eq_mul]
      have pairing_nonneg_2 : 0 ≤ dual_vector_sum_formula p 1 (weighted_finsupp_sum_def p r m) := weighted_sum_nonneg_graded_ideal_witt_constructions house_one_le_one_house_function_and_theta_polynomials _
      have h_pairing_nonneg : 0 ≤ dual_vector_sum_formula p 1 R' := weighted_sum_nonneg_graded_ideal_witt_constructions house_one_le_one_house_function_and_theta_polynomials _
      have energy_approx_eq : variable_to_truncated_witt_vector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m index_type_convenience.teichmuller_product ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := by
        have := algebra_map_homogeneous_degree_bound (p := p) (dep := ring_dim_constant r m) (K := entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ => Nat.le_add_left 1 m)
          (isHomogeneous_X (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_convenience.teichmuller_product : index_type_convenience r))
        exact mem_closed_sublevel_iff.2 fun b hb => by rw [mem_valuation_set_iff_val_eq.1 this b hb]; simp
      have hg : g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (dual_vector_sum_formula p 1 (weighted_finsupp_sum_def p r m)) := by
        rw [g_def, polynomial_maps_to_monomial_of_weighted_finsupp]; exact monomial_in_weighted_sublevel_set _ _ le_rfl
      obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range quaternion_complex_linear_matrix, variable_to_truncated_witt_vector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m index_type_convenience.teichmuller_product ^ i * g ^ (quaternion_complex_linear_matrix - 1 - i) :=
        ⟨_, rfl⟩
      have h_geom_sum : S * (variable_to_truncated_witt_vector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m index_type_convenience.teichmuller_product - g) = variable_to_truncated_witt_vector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m index_type_convenience.teichmuller_product ^ quaternion_complex_linear_matrix - g ^ quaternion_complex_linear_matrix := by
        rw [hS]; exact geom_sum₂_mul _ _ _
      have h_remainder_4 : S ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (quaternion_complex_linear_matrix + quaternion_complex_linear_matrix * dual_vector_sum_formula p 1 (weighted_finsupp_sum_def p r m)) := by
        rw [hS]
        refine Submodule.sum_mem _ fun i substitute_two_var_weight_bound_inductive_estimates => ?_
        have hi' : i < quaternion_complex_linear_matrix := Finset.mem_range.1 substitute_two_var_weight_bound_inductive_estimates
        refine weighted_sublevel_set_monotone ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 energy_approx_eq i) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hg (quaternion_complex_linear_matrix - 1 - i)))
        have e1 : (i : ℝ) ≤ quaternion_complex_linear_matrix := by exact_mod_cast hi'.le
        have e2 : ((quaternion_complex_linear_matrix - 1 - i : ℕ) : ℝ) ≤ quaternion_complex_linear_matrix := by exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
        have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_right e2 pairing_nonneg_2
        linarith
      have hrel : variable_to_truncated_witt_vector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m index_type_convenience.teichmuller_product - g ∈ submodule_single p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k := by
        have := hR p r m k 6 from_membership
        have nonzero_weight_existence_main_implication_chains_2 : rel r 6 = X index_type_convenience.teichmuller_product - power_param r := rfl
        rw [nonzero_weight_existence_main_implication_chains_2] at this
        simp only [map_sub, map_X] at this
        rw [g_def]
        exact this
      have hc : minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial A 1) * monomial R' 1 ∈
          weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim_constant r m) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (6 * r ^ 4 * dual_vector_sum_formula p 1 A + dual_vector_sum_formula p 1 R') :=
        mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_minus_endo_mem (monomial_in_weighted_sublevel_set _ _ le_rfl)
      have heq : minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial a 1) =
          variable_to_truncated_witt_vector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m index_type_convenience.teichmuller_product ^ quaternion_complex_linear_matrix * (minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial A 1) * monomial R' 1) -
          (variable_to_truncated_witt_vector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m index_type_convenience.teichmuller_product - g) *
            (S * (minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial A 1) * monomial R' 1)) := by
        rw [hsplit, h_monomial_eq]
        linear_combination (minus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial A 1) * monomial R' 1) * h_geom_sum
      have product_manifold_block_decomposition : 6 * (r : ℝ) ^ 4 * dual_vector_sum_formula p 1 A ≤ 6 * (r : ℝ) ^ 4 * D1 :=
        mul_le_mul_of_nonneg_left h_val_nonneg (by positivity)
      have matrix_auxiliary_linear_relation_existence : (6 * (r : ℝ) ^ 4 - 1) * dual_vector_sum_formula p 1 A ≤ (6 * (r : ℝ) ^ 4 - 1) * D1 :=
        mul_le_mul_of_nonneg_left h_val_nonneg (by linarith)
      have bounded_rational_combination : 0 ≤ (quaternion_complex_linear_matrix : ℝ) * dual_vector_sum_formula p 1 (weighted_finsupp_sum_def p r m) := mul_nonneg (Nat.cast_nonneg _) pairing_nonneg_2
      rw [heq]
      refine Submodule.sub_mem _
        (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) (weighted_sublevel_set_monotone ?_ hc))
        (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) (weighted_sublevel_set_monotone ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_remainder_4 hc)))
      · rw [h_log_le_sub_one]; nlinarith
      · rw [h_log_le_sub_one]; nlinarith
  rw [← h1 Q, (plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m Q).as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have h_nat_degree_bound : (monomial a ((plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m Q).coeff a) : computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ring_dim_constant r m)) =
      (plus_endomorphism p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m Q).coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h_nat_degree_bound, map_smul]
  exact Submodule.smul_mem _ _ (key a ha)

end bounded_height_framework.A
