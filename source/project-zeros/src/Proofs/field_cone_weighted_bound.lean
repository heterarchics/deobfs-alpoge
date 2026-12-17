module
public import Proofs.field_approx_distance
public import Proofs.recursive_lower_bound
public import Proofs.locality_counting_bounds
public import Proofs.recursive_approximation_field
public import Proofs.measure_approximation_bound
public import Proofs.tuple_reduction_approximation
public import Proofs.entropy_mutual_info_bound
public import Proofs.main_inequality_alpha_bound
public import Proofs.modular_approximation_bound

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem field_cone_final_bound (hR : additive_combinatorics_sieve.Field.field_galois_approximation.local_uniqueness_property L) : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (sc sc' : sieve_parameter_context)
    (g : Parameters) (p₀ : place_type_measure_minkowski_constructions L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only)
    (C : filtration_data_field_galois_approximation g sc'.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T))) (G₀ e₀ ε₀ : ℝ),
    G.parameter_constraints_modular_lift_approximations w c sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    sc'.T = sc.T ^ 20 → sc.T ^ 8 ≤ (G.N : ℝ) → (G.N : ℝ) ≤ 2 * sc.T ^ 8 → sc.T ^ 20 ≤ g.β →
    sc'.e ≤ (sc'.T ^ 2)⁻¹ → 0 < G.n →
    (Fintype.card w.D : ℝ) * Real.log (G.M 0 : ℝ) ≤ sc.T →
    ∀ (extended_configuration_data : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc'.ω τ' (G.modulus_exponent_shifted k) sc'.n (C.S r τ').iterative_join G₀ G₀ e₀ sc'.τ ε₀)
      (lie_exp_nilpotent_decomposition : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc'.ω τ' (G.M k) sc'.n (C.S r τ').iterative_join G₀ G₀ e₀ sc'.τ ε₀),
    (∀ r k τ' (X : product_finite_type → vec_mod_q w.D (G.modulus_exponent_shifted k)), uniform_random_variable X → norm_from_origin ((extended_configuration_data r k τ').Y X) ≤ 2 * √sc.T) →
    ∀ (N₀ : ℕ) [NeZero N₀], Nat.Coprime N₀ (G.q₀ : ℕ) → (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) ≤ sc.T →
    (∃ A : ℝ, 0 ≤ A ∧ (Ideal.absNorm (Ideal.span {G.reversed_polynomial_eval, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card w.D ∧
      (G.N : ℝ) * w.supported_by_K_only ^ 2 * A * N₀ * sc.T ^ 40 ≤ G.M 0) →
    ∀ κ : ℝ, 0 ≤ κ → 16 * (G.n : ℝ) * (Fintype.card w.D : ℝ) * κ * sc.T ≤ 1 →
    (∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
      -κ ≤ inner_product_form (kernel_quotient_path_construction w.W fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (G.lambda_at_least_100 0 o))
        ((lie_exp_nilpotent_decomposition (G.n - k) k τ').Y fun o => basis_repr_to_zmod (w.basis_poly_term 1) (G.M k) (G.lambda_at_least_100 k o))) →
    inner_product_form (kernel_quotient_path_construction w.W fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (G.lambda_at_least_100 0 o))
                        (span_of_finset_pairwise Finset.univ fun τ' => (lie_exp_nilpotent_decomposition G.n 0 τ').Y fun o => basis_repr_to_zmod (w.basis_poly_term 1) (G.M 0) (G.lambda_at_least_100 0 o)) ≤
      1 / (2 * sc.T) := by
  obtain ⟨c₁, h_det_norm_lower_bound⟩ := field_approximation_distance_bound hR
  obtain ⟨c₂, h_approx_cond_14⟩ := field_galois_action_distance_bound hR
  refine ⟨max (max c₁ c₂) 4, ?_⟩
  intro w sc sc' g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF hT' hN1 hN2 hβ coroot_commutes_with_other_e quadratic_form_real_part_nonnegativity omega1_relation extended_configuration_data lie_exp_nilpotent_decomposition left_kernel_of_one_minus_eps N₀ _ hN₀ h_extra_hypothesis_3 hA κ hκ h_tower_bound_2 hpos
  obtain ⟨A, h_poly_coeff_nonneg, h_norm_bounds, h_extra_21⟩ := hA
  have hF₁ : G.parameter_constraints_modular_lift_approximations w c₁ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.monotone_in_c_recursive_approximation (by omega)
  have hF₂ : G.parameter_constraints_modular_lift_approximations w c₂ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.monotone_in_c_recursive_approximation (by omega)
  have iterated_bounds : G.parameter_constraints_modular_lift_approximations w 4 sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.monotone_in_c_recursive_approximation (by omega)
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_z_power_bound : (100 : ℝ) ≤ sc'.T := sc'.sc_T_lower_bound
  have beta_ne_zero : 0 ≤ g.β := le_trans (by positivity) hβ
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  have moller_column_decomposition : (1 : ℝ) ≤ d := by
    rw [hd, w.card_D_eq_finrank]
    exact_mod_cast Module.finrank_pos
  have h_card_le_bound_3 : d ≤ w.supported_by_K_only := w.card_D_le_bound
  have h_support_bound_8 : w.supported_by_K_only ^ 10 ≤ sc'.T := hF.beta_T_bounds.2.2.2
  have h_supported_by_k_2 : (1 : ℝ) ≤ w.supported_by_K_only := le_trans moller_column_decomposition h_card_le_bound_3
  have h_case : w.supported_by_K_only ≤ sc.T ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
    rw [← pow_mul, show 2 * 10 = 20 by norm_num, ← hT']
    exact h_support_bound_8
  have h_card_eq_d : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = d := by
    rw [hd, w.card_D_eq_finrank]
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast IsGalois.card_aut_eq_finrank ℚ L
  have eta_in_interval : sc'.T ^ 4 ≤ (G.u : ℝ) := iterated_bounds.tendsto_bound
  have u_pos : (0 : ℝ) < G.u := lt_of_lt_of_le (by positivity) eta_in_interval
  have h_card_le_t_2 : (G.n : ℝ) ≤ sc'.T := by
    have := hF.card_le
    nlinarith
  have norm_sq_eq_3 : (G.n : ℝ) / G.u ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ u_pos]
    have h_bound_86 : (sc.T ^ 40)⁻¹ * sc'.T ^ 4 = sc'.T ^ 2 := by
      rw [hT']; field_simp
    have h2 : sc'.T ≤ sc'.T ^ 2 := by nlinarith
    calc (G.n : ℝ) ≤ sc'.T ^ 2 := le_trans h_card_le_t_2 h2
      _ = (sc.T ^ 40)⁻¹ * sc'.T ^ 4 := h_bound_86.symm
      _ ≤ (sc.T ^ 40)⁻¹ * G.u := mul_le_mul_of_nonneg_left eta_in_interval (by positivity)
  have g_pos_2 : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (G.M 0))
  have h_ratio_bound_8 : (G.N : ℝ) * w.supported_by_K_only ^ 2 * A * N₀ / G.M 0 ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ g_pos_2, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact h_extra_21
  set h_inv_lam_pow_ineq : ℝ := (G.n : ℝ) / G.u + G.N * w.supported_by_K_only ^ 2 * A * N₀ / G.M 0 with h_scaling_factor
  have nonneg_4 : 0 ≤ h_inv_lam_pow_ineq := by positivity
  have h_upper_bound_11 : h_inv_lam_pow_ineq ≤ 2 * (sc.T ^ 40)⁻¹ := by linarith
  have h_growth_bound_6 : 2 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (4 : ℝ) ≤ sc.T ^ 40 := le_trans (by norm_num) (le_trans h_sc_lower_bound (le_self_pow₀ analytic_approx (by norm_num)))
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hu : h_inv_lam_pow_ineq ≤ 1 / 2 := le_trans h_upper_bound_11 h_growth_bound_6
  obtain ⟨gc, expression_valuation_geometric_conditions_5, alg_elem_in_bot_over_alg_closed, h_det_is_unit_2, h_continuous_ext⟩ := G.flat_measure_construction hN₀ h_poly_coeff_nonneg h_norm_bounds
  have hB := h_det_norm_lower_bound w sc' g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF₁ extended_configuration_data lie_exp_nilpotent_decomposition
  have hsplit := field_distance_bound_recursive_approximation w G C hF quadratic_form_real_part_nonnegativity lie_exp_nilpotent_decomposition
  have hB' : dist ((w.pair_equiv_fin_mul p₀).base_point (g.β.toNNReal • (G.field_main_construction_recursive_approximation w (fun r τ' => (C.S r τ').iterative_join) lie_exp_nilpotent_decomposition ⊞₂
        G.field_secondary_construction w (fun r τ' => (C.S r τ').iterative_join) lie_exp_nilpotent_decomposition)))
      ((w.pair_equiv_fin_mul p₀).base_point (g.β.toNNReal • G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data)) ≤
      G.n * g.β / sc'.T + 20 * sc'.e * g.β := by
    have h1 : dist ((w.pair_equiv_fin_mul p₀).base_point (g.β.toNNReal • (G.field_main_construction_recursive_approximation w (fun r τ' => (C.S r τ').iterative_join) lie_exp_nilpotent_decomposition ⊞₂
        G.field_secondary_construction w (fun r τ' => (C.S r τ').iterative_join) lie_exp_nilpotent_decomposition)))
        ((w.pair_equiv_fin_mul p₀).base_point (g.β.toNNReal • G.family_from_modified_indexed_data w (fun r τ' => (C.S r τ').iterative_join) lie_exp_nilpotent_decomposition)) ≤ g.β * (20 * sc'.e) := by
      refine (((w.pair_equiv_fin_mul p₀).g_lipschitz_and_bilinear_bound _ _).1.trans (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (w.pair_equiv_fin_mul p₀).sub_unit_trivial _ _)).trans ?_
      rw [normed_smul_metric_space.dist_smul_nnreal, Real.coe_toNNReal _ beta_ne_zero, dist_comm]
      exact mul_le_mul_of_nonneg_left hsplit beta_ne_zero
    have h2 := dist_triangle ((w.pair_equiv_fin_mul p₀).base_point (g.β.toNNReal • (G.field_main_construction_recursive_approximation w (fun r τ' => (C.S r τ').iterative_join) lie_exp_nilpotent_decomposition ⊞₂
        G.field_secondary_construction w (fun r τ' => (C.S r τ').iterative_join) lie_exp_nilpotent_decomposition)))
      ((w.pair_equiv_fin_mul p₀).base_point (g.β.toNNReal • G.family_from_modified_indexed_data w (fun r τ' => (C.S r τ').iterative_join) lie_exp_nilpotent_decomposition))
      ((w.pair_equiv_fin_mul p₀).base_point (g.β.toNNReal • G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data))
    linarith
  have hS : ∀ j < G.N, dist ((w.pair_equiv_fin_mul p₀).base_point (g.β.toNNReal • (gc j • G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data)))
      ((w.pair_equiv_fin_mul p₀).base_point (g.β.toNNReal • G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data)) ≤
      2 * G.n * g.β / sc'.T + 20 * G.n * sc'.e * g.β := fun j hj =>
    h_approx_cond_14 w sc' g p₀ τ₀ τ₁ (G.reduce_N_to_zero j hj) C G₀ e₀ ε₀ (hF₂.reduce_N_to_zero j hj) extended_configuration_data (gc j) (fun k hk => (alg_elem_in_bot_over_alg_closed j hj).1 k hk)
  have hTT' : sc.T + 1 ≤ sc'.T := by
    rw [hT']
    have h2 : sc.T ^ 2 ≤ sc.T ^ 20 := pow_le_pow_right₀ analytic_approx (by norm_num)
    nlinarith
  have h_continuous_3 : d * Real.log (N₀ : ℝ) + Real.log 2 ≤ sc'.T := by
    have : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    linarith
  have hcop := main_theorem_lower_bound w sc' g p₀ G C extended_configuration_data lie_exp_nilpotent_decomposition quadratic_form_real_part_nonnegativity N₀ gc expression_valuation_geometric_conditions_5 h_continuous_ext (fun j hj => h_det_is_unit_2.1.comp fun x => x ⟨j, hj⟩)
    hκ hB' hS hpos h_continuous_3 hu
  have hvol := ((w.pair_equiv_fin_mul p₀).g_lipschitz_and_bilinear_bound
    (g.β.toNNReal • G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data) 0).2.1
  have h_card_product_3 : Real.log (Fintype.card (vec_mod_q w.D N₀) : ℝ) ≤ sc.T := by
    show Real.log (Fintype.card (w.D → ZMod N₀) : ℝ) ≤ sc.T
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    exact h_extra_hypothesis_3
  have hε : (0 : ℝ) < (sc.T ^ 3)⁻¹ := by positivity
  have epsilon_minus_one_mem : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
  have hsum := additive_combinatorics_sieve.Field.field_galois_approximation.averaged_lower_bound w p₀ _ hvol (fun (j : Fin G.N) => expression_valuation_geometric_conditions_5 j) h_det_is_unit_2 valuation_subring_integral.le h_card_product_3 hε epsilon_minus_one_mem (fun j => hcop j j.2)
  have hX : norm_from_origin (G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data) ≤ (G.n * d) * (2 * √sc.T) := by
    unfold field_data_structure_field_valuation_galois.family_from_indexed_data
    have h0 := additive_combinatorics_sieve.sum_zero_is_zero_cone_insert_inner_product (X := w.W.M.F) (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
    calc norm_from_origin (span_of_finset_pairwise (Finset.range G.n ×ˢ Finset.univ) fun computable_tau => (extended_configuration_data (G.n - computable_tau.1) computable_tau.1 computable_tau.2).Y (G.X computable_tau.1))
        = dist (span_of_finset_pairwise (Finset.range G.n ×ˢ Finset.univ) fun computable_tau => (extended_configuration_data (G.n - computable_tau.1) computable_tau.1 computable_tau.2).Y (G.X computable_tau.1))
            (span_of_finset_pairwise (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))) fun _ => (0 : w.W.M.F)) := by
          rw [h0]; rfl
      _ ≤ ∑ computable_tau ∈ Finset.range G.n ×ˢ Finset.univ, dist ((extended_configuration_data (G.n - computable_tau.1) computable_tau.1 computable_tau.2).Y (G.X computable_tau.1)) 0 :=
          dist_weighted_avg_le_sum_dist _ _ _
      _ ≤ ∑ sum_idx ∈ Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 2 * √sc.T :=
          Finset.sum_le_sum fun computable_tau h_aeval_ne_zero_6 => left_kernel_of_one_minus_eps _ _ _ _
            (G.X_k_satisfies_recursive_approximation (Finset.mem_range.1 (Finset.mem_product.1 h_aeval_ne_zero_6).1))
      _ = (G.n * d) * (2 * √sc.T) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
          push_cast
          rw [h_card_eq_d]
  have hD : dist ((w.pair_equiv_fin_mul p₀).base_point (g.β.toNNReal • G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data)) filtration_data_field_galois_approximation.o ≤
      g.β * norm_from_origin (G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data) := by
    rw [(w.pair_equiv_fin_mul p₀).dist_projection_to_origin_eq_norm]
    calc norm_from_origin (g.β.toNNReal • G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data).is_rat_of
        ≤ norm_from_origin (g.β.toNNReal • G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data) :=
          step_function_structure_entropy_decomposition_determinant.le_R (w.pair_equiv_fin_mul p₀).sub_unit_trivial _
      _ = g.β * norm_from_origin (G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data) := by
          rw [normed_smul_metric_space.norm_smul_nnreal, Real.coe_toNNReal _ beta_ne_zero]
  have key : ∀ a b : ℕ, a + 1 ≤ b → 2 * (sc.T ^ b)⁻¹ ≤ (sc.T ^ a)⁻¹ := by
    intro a b hab
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    calc 2 * sc.T ^ a ≤ sc.T * sc.T ^ a := by nlinarith [pow_pos valuation_subring_integral a]
      _ = sc.T ^ (a + 1) := by ring
      _ ≤ sc.T ^ b := pow_le_pow_right₀ analytic_approx hab
  have h_mutual_info_bound_2 : entropy_growth_bound h_inv_lam_pow_ineq sc'.T ≤ 3 * (sc.T ^ 3)⁻¹ := by
    have hx : h_inv_lam_pow_ineq ≤ ((sc.T ^ 3)⁻¹) ^ 4 := by
      rw [inv_pow, ← pow_mul]; exact le_trans h_upper_bound_11 (key _ _ (by norm_num))
    have h_prod_ne_zero : h_inv_lam_pow_ineq * sc'.T ≤ ((sc.T ^ 3)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul]
      have h1 : 2 * (sc.T ^ 40)⁻¹ * sc'.T = 2 * (sc.T ^ 20)⁻¹ := by
        rw [hT']; field_simp; try ring
      calc h_inv_lam_pow_ineq * sc'.T ≤ 2 * (sc.T ^ 40)⁻¹ * sc'.T := mul_le_mul_of_nonneg_right h_upper_bound_11 (by linarith)
        _ = 2 * (sc.T ^ 20)⁻¹ := h1
        _ ≤ (sc.T ^ (3 * 2))⁻¹ := key _ _ (by norm_num)
    have h2 := entropy_and_mutual_information_bounds.upper_bound_entropy_and_mutual_information_bounds nonneg_4 hε.le hu hx h_prod_ne_zero
    linarith
  have hF0 : 0 ≤ entropy_growth_bound h_inv_lam_pow_ineq sc'.T := Real.sqrt_nonneg _
  have h_log_ge_one_5 : (4 : ℝ) ≤ Real.log 100 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h := Real.exp_one_lt_d9
    have h0 := (Real.exp_pos 1).le
    calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 4 := by gcongr
      _ ≤ 100 := by norm_num
  have log_u_bound : 12 ≤ Real.log (G.u : ℝ) := by
    have h1 := Real.log_le_log (by positivity) eta_in_interval
    have h3 : Real.log (sc'.T ^ 4) = 4 * Real.log sc'.T := by rw [Real.log_pow]; norm_num
    have h2 := Real.log_le_log (by norm_num) h_z_power_bound
    linarith
  have h_mul_vec_zero : ((G.u : ℕ) : ℝ) ^ (2 * G.n) ≤ (G.M 0 : ℝ) := by
    have hB1 : (1 : ℝ) ≤ (G.B₀ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    simp only [field_data_structure_field_valuation_galois.M, field_data_structure_field_valuation_galois.u, Nat.sub_zero]
    push_cast
    rw [← pow_mul, show G.e * (2 * G.n) = 2 * G.e * G.n by ring]
    nlinarith [pow_pos (show (0 : ℝ) < ((G.q₀ : ℕ) : ℝ) by exact_mod_cast G.q₀.2.pos) (2 * G.e * G.n)]
  have h_log_nonneg_16 : 2 * (G.n : ℝ) * Real.log (G.u : ℝ) ≤ Real.log (G.M 0 : ℝ) := by
    have h := Real.log_le_log (by positivity) h_mul_vec_zero
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h
    linarith
  have moller_character_formula : (0 : ℝ) ≤ d := by linarith
  have h_nonneg_cast : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have h_applied_8 : 24 * ((G.n : ℝ) * d) ≤ sc.T := by
    have e1 : 0 ≤ (G.n : ℝ) * d * (2 * Real.log (G.u : ℝ) - 24) := mul_nonneg (mul_nonneg h_nonneg_cast moller_character_formula) (by linarith)
    have e2 := mul_le_mul_of_nonneg_left h_log_nonneg_16 moller_character_formula
    have bounded_rational_projection_from_linear_map : (G.n : ℝ) * d * (2 * Real.log (G.u : ℝ) - 24) = d * (2 * (G.n : ℝ) * Real.log (G.u : ℝ)) -
      24 * ((G.n : ℝ) * d) := by ring
    linarith
  have hnm : (G.n : ℝ) ≤ G.n * d := le_mul_of_one_le_right h_nonneg_cast moller_column_decomposition
  have h_kappa_le_sc_t : 16 * ((G.n : ℝ) * d) * κ * sc.T ≤ 1 := by
    have e : 16 * ((G.n : ℝ) * d) * κ * sc.T = 16 * G.n * d * κ * sc.T := by ring
    rw [e]; exact h_tower_bound_2
  have h_log_height_nonneg_4 : 0 ≤ norm_from_origin (G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data) := dist_nonneg
  exact main_inequality_bound.main_inequality_bound_alpha (T := sc.T) (T' := sc'.T) (N := (G.N : ℝ)) (β := g.β)
    (n := (G.n : ℝ)) (m := (G.n : ℝ) * d) (κ := κ) (F := entropy_growth_bound h_inv_lam_pow_ineq sc'.T)
    (X := norm_from_origin (G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data))
    (D := dist ((w.pair_equiv_fin_mul p₀).base_point (g.β.toNNReal • G.family_from_indexed_data w (fun r τ' => (C.S r τ').iterative_join) extended_configuration_data)) filtration_data_field_galois_approximation.o)
    (h_eps_bound_2 := G.n * g.β / sc'.T + 20 * sc'.e * g.β) (h_ratio := 2 * G.n * g.β / sc'.T + 20 * G.n * sc'.e * g.β)
    (e' := sc'.e) (c := w.supported_by_K_only) h_sc_lower_bound hT' hN1 hN2 hβ coroot_commutes_with_other_e h_nonneg_cast hnm h_applied_8 hκ h_kappa_le_sc_t hF0 h_mutual_info_bound_2 h_log_height_nonneg_4 hX
    dist_nonneg hD le_rfl le_rfl (by linarith) h_case hsum

end additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
