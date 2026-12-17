import Proofs.bounded_valuation_bounds
import Proofs.free_torsion_projection

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.valuation_gauss_sum_transcendence
open Matrix matrix_quadratic_form_bounds theta_series_lie_algebra.lie_algebra_height_and_submodule theta_series_lie_algebra.lie_algebra_height_and_submodule.I
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence quotient_ker_one_minus_sigma_mod_range)
open bilinear_form_shift_operator (apply_group_element_at_index evaluate_over_D structure_morphism_data)
variable {g r : ℕ}

lemma co_decomposition_formula (E : Ext) (M : ℕ) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (k : coefficient_sum_type g r M) :
    co M T k = smul_linear_map T (apply_group_element_at_index M fun i => ((k.2 i : ℕ) : ℤ)) (indicator_index k.1) := by
  rw [(((E.b.2.1 g r).1 T hT).2.2.2 M k).1, smul_linear_map, box_sum_over_finite_set]
  simp only [← indicator_cast_eq, Rat.cast_intCast]
  congr 2
lemma J_commutes_left_right_diag : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [toR, J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
lemma integer_jordan_block_rational : omega_is_good (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [omega_is_good, J, one_apply]
lemma sum_compat (τ : triplet_structure g) (x y z : fin_g_coproduct g → ℝ) {γ : matrix_over g ℝ} (hγ : γᵀ * J (Fin g) ℝ * γ = J (Fin g) ℝ) :
    ex ((-alternating_form (γ *ᵥ z) (γ *ᵥ y) / 2 : ℝ) : ℂ) * structure_morphism_data (-J (Fin g) ℤ) x (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) (z + y) =
      ex ((-alternating_form x z / 2 : ℝ) : ℂ) * lower_tail_sup τ (x + z) y := by
  have : alternating_form (γ *ᵥ z) (γ *ᵥ y) = alternating_form z y := by
    rw [alternating_form, alternating_form, ← vecMul_transpose γ z, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hγ]
  rw [this, trace_norm_lt_one, lower_tail_eq_indicator_icio, lower_tail_eq_indicator_icio, alternating_form_add_right, alternating_form_add_left, ← add_assoc, ← mul_assoc, ← mul_assoc, ← matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.exp_addition_formula,
    ← matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.exp_addition_formula]
  congr 2; push_cast; ring
lemma root_of_unity_power_trace_identities_and_valuation_bounds_3 {N q : ℕ} (h : q ∣ N) (triangular_action_conditions : N ≠ 0) (n : ℤ) : ex (n / q) ^ N = 1 := by
  obtain ⟨t, rfl⟩ := h
  rw [div_eq_mul_one_div, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.exp_int_one, pow_mul, over_implies n (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.primitive_root_exp_one_over_n (left_ne_zero_of_mul triangular_action_conditions)).pow_eq_one, one_pow]

theorem quadratic_form_prop_consequence : derivation_eval_structure.ext_implies_measure_rank_bound_chain := by
  intro E h0 h1 period_domain_implies_product_expansion triple_product_cubic_bound submatrix_2 dg g
  refine derivation_eval_structure.subset_of_null_is_null (fiber_image_set_finite_branch_covering E h0 h1 triple_product_cubic_bound submatrix_2 dg g) fun M M0 ⟨_, V⟩ r => ?_
  obtain ⟨ne, c, C, V⟩ := V r
  obtain ⟨c₁, b₁⟩ := ((((derivation_eval_structure.e7_structure.const (2 * M)).mul (derivation_eval_structure.e7_structure.identity_is_polynomial_growth.pow 2)).add derivation_eval_structure.e7_structure.iterate_R_ge_two).pow c).add
    (((derivation_eval_structure.e7_structure.const (c * (r ^ 2 + 1))).mul (derivation_eval_structure.e7_structure.const (C + 1 + Fintype.card (coefficient_sum_type g r M)))).add
      ((derivation_eval_structure.e7_structure.iterate_R_ge_two.mul derivation_eval_structure.e7_structure.identity_is_polynomial_growth).pow (Fintype.card (fin_g_coproduct g))))
  refine ⟨c₁, fun T k α D conditional_select of_symm_c ⟨zero_pos_def, A, hA⟩ => ?_⟩
  obtain ⟨γ, hγ, b, s, hs, rfl⟩ := (((E.weight_div_mul_left.2.1 g r).1 ℚ).1 α).1 of_symm_c
  have hT := conditional_select.1
  have hτ : delta_i T ∈ symm_implies g := hT.2
  obtain ⟨eT, subspace_family_trivial, -⟩ := (E.weight_div_mul_left.2.2.1 g r).1 T hT
  have e' := ((E.weight_div_mul_left.2.2.1 g r).2.1 _ hτ (abs_ev T) _ subspace_family_trivial).2.2.2.2 γ hγ b s hs
  rw [eT] at e'
  obtain ⟨hτ', h_chain_boxes, -⟩ := ((E.fr.hL2 g).2.2.2 γ hγ).2 _ hτ
  obtain ⟨m', t1, t2, sum_bounded_by_next_growth, -⟩ := (E.weight_div_mul_left.2.2.1 g r).2.1 _ hτ' (toR γ * abs_ev T + map_to_real_x b)
    (at_5 T + real_cast_bound_at_level (map_to_real_x s + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (toR γ * abs_ev T))) (subspace_family_trivial.add (IsSymm.map
    ((hs.map _).add ((((E.weight_div_mul_left.1 g r).1 ℝ 0 0 0 0 0 (map_to_real_x b) (toR γ * abs_ev T) 0 0).2.2.2.1).smul (2 : ℝ)⁻¹)) _))
  have galois_descent_criterion_number_theoretic_transfer : (D : ℚ) ≠ 0 := by exact_mod_cast zero_pos_def.ne'
  have h_d_ne_zero_3 : (D : ℝ) ≠ 0 := by exact_mod_cast zero_pos_def.ne'
  have en : ∀ p q, six_zero_instance γ b s (g_inverse_lipschitz g r p) (g_inverse_lipschitz g r q) = A (g_inverse_lipschitz g r p) (g_inverse_lipschitz g r q) / D := fun p q => by
    have := congrFun (congrFun hA (g_inverse_lipschitz g r p)) (g_inverse_lipschitz g r q)
    rw [map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ galois_descent_criterion_number_theoretic_transfer]
  let A₀ : matrix_over g ℤ := of fun i j => A (g_inverse_lipschitz g r (.inl i)) (g_inverse_lipschitz g r (.inl j))
  let B : theta_series_lie_algebra.is_product_function g r ℤ := of fun i j => A (g_inverse_lipschitz g r (.inl i)) (g_inverse_lipschitz g r (.inr (.inr j)))
  let S : neighborhood_structure r ℤ := of fun i j => A (g_inverse_lipschitz g r (.inr (.inl i))) (g_inverse_lipschitz g r (.inr (.inr j)))
  have a0 : omega_is_good A₀ = (D : ℚ) • γ := by
    ext i j
    have : γ i j = A₀ i j / D := by simpa [six_zero_instance, fromBlocks_2, A₀, B, S] using en (.inl i) (.inl j)
    rw [Matrix.smul_apply, this, smul_eq_mul, mul_div_cancel₀ _ galois_descent_criterion_number_theoretic_transfer]; rfl
  have index_three : ∀ i j, map_to_real_x b i j = B i j / D := fun i j => by
    have : b i j = B i j / D := by simpa [six_zero_instance, fromBlocks_2, A₀, B, S] using en (.inl i) (.inr (.inr j))
    rw [map_to_real_x, map_apply, this]; push_cast; rfl
  have s0 : ∀ m : Fin r → ℤ, zeta_first_n_coords (real_cast_bound_at_level (map_to_real_x s)) m / 2 = (m ⬝ᵥ S *ᵥ m : ℤ) / (2 * D : ℕ) := fun m => by
    have e1 : map_to_real_x s = (D : ℝ)⁻¹ • S.map (Int.cast : ℤ → ℝ) + (2 : ℝ)⁻¹ • ((map_to_real_x b)ᵀ * J (Fin g) ℝ * map_to_real_x b) := by
      ext i j
      have : s i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j = S i j / D := by
        simpa [six_zero_instance, fromBlocks_2, A₀, B, S] using en (.inr (.inl i)) (.inr (.inr j))
      rw [sub_eq_iff_eq_add] at this
      rw [← J_commutes_left_right_diag, map_to_real_x, map_apply, this]
      simp only [toR, map_to_real_x, Matrix.add_apply, Matrix.smul_apply, map_apply, mul_apply, transpose_apply, smul_eq_mul]
      push_cast; ring
    have e2 := alternating_form_antisym (map_to_real_x b *ᵥ evaluate_over_D m) (map_to_real_x b *ᵥ evaluate_over_D m)
    rw [quadratic_form_of_real_lift, e1, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, bilinear_J_identity,
      show alternating_form (map_to_real_x b *ᵥ evaluate_over_D m) (map_to_real_x b *ᵥ evaluate_over_D m) = 0 by linarith, smul_zero, add_zero]
    simp only [evaluate_over_D, dotProduct, mulVec, map_apply, smul_eq_mul]
    push_cast; ring
  have tr : ∀ X : matrix_over g ℚ, toR X = (Rat.castHom ℝ).mapMatrix X := fun _ => rfl
  have diagonal_torus_element_root_group_frobenius : ∀ X : matrix_over g ℤ, omega_is_good X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have g1 := SymplecticGroup.mem_iff'.1 hγ
  have g2 : (toR γ)ᵀ * J (Fin g) ℝ * toR γ = J (Fin g) ℝ := by
    have := congrArg toR g1
    rwa [tr (_ * _), map_mul, map_mul, ← tr (J _ _), J_commutes_left_right_diag] at this
  have eta2_over_eta3_cubed : toR γ * -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) = 1 := mul_eq_one_comm.1 (by
    rw [neg_mul, mul_assoc, mul_assoc, ← mul_assoc (toR γ)ᵀ, g2, J_squared, neg_neg])
  have a1 : toR (omega_is_good A₀) = (D : ℝ) • toR γ := by rw [a0]; ext i j; simp [toR]
  have analytic_zeta_polynomial_dependence_result : ∀ i j, (-(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ)) i j =
      (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) : matrix_over g ℤ) i j / D := fun i j => by
    have : toR (omega_is_good (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ))) = (D : ℝ) • -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) := by
      rw [diagonal_torus_element_root_group_frobenius, map_neg, map_mul, map_mul, ← diagonal_torus_element_root_group_frobenius (J _ _), integer_jordan_block_rational, tr, map_neg, map_mul, map_mul, ← tr (J _ _), J_commutes_left_right_diag,
        smul_neg, ← smul_mul_assoc, ← mul_smul_comm, ← transpose_smul, ← a1]; rfl
    have := congrFun (congrFun this i) j
    rw [Matrix.smul_apply, smul_eq_mul, toR, omega_is_good, map_apply, map_apply, Rat.cast_intCast] at this
    rw [this, mul_div_cancel_left₀ _ h_d_ne_zero_3]
  obtain ⟨σ, n, x, h_prime_order, key⟩ := period_domain_implies_product_expansion.1 g A₀ D zero_pos_def (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change omega_is_good _ = omega_is_good _
      have : omega_is_good A₀ᵀ = (omega_is_good A₀)ᵀ := rfl
      rw [diagonal_torus_element_root_group_frobenius, diagonal_torus_element_root_group_frobenius, map_mul, map_mul, map_zsmul, ← diagonal_torus_element_root_group_frobenius, ← diagonal_torus_element_root_group_frobenius, ← diagonal_torus_element_root_group_frobenius, this, a0, integer_jordan_block_rational, transpose_smul, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, g1, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1; push_cast; ring)) _ hτ _ hτ' (by
    rw [a1, h_chain_boxes, smul_mul_assoc, mul_smul_comm, nonsing_inv_mul_cancel_right _ _
      ((isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ eta2_over_eta3_cubed))])
  simp only [a1, smul_mulVec, inv_smul_smul₀ h_d_ne_zero_3] at key
  have triangular_action_conditions : 2 * M * D ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, k_prime_bound, fd, le, seminorm_vanishes_on_j, conditional_vector_map, local_coefficient, one_point_weighted_sum_probabilistic_independence_bounds, ok⟩ := V T k conditional_select (2 * M * D ^ 2) r (Finset.univ.image indicator_index)
    (Nat.pos_of_ne_zero triangular_action_conditions) fun m hm => by
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hm
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
      rcases o with _ | p
      · simp [indicator_index]
      · simp only [indicator_index, Option.elim_some]; split_ifs <;> simp
  have N2 : 2 * (2 * M * D ^ 2) ^ 2 ≠ 0 := by positivity
  rw [← e'] at m' t1 t2 sum_bounded_by_next_growth
  obtain ⟨norm_of_matrix_mul_vec, ht⟩ := scaled_vector_bound_trace_identities_and_valuation_bounds (k := k') h1 local_coefficient (div_ne_zero h_prime_order k_prime_bound) (ne _ m') fun p => by
    obtain ⟨a₁, e1⟩ := divisibility_lift_trace_identities_and_valuation_bounds (N := M) (N' := M * D) ⟨D, rfl⟩ (by positivity) fun i => ((p.2 i : ℕ) : ℤ)
    obtain ⟨a₂, e2⟩ := divisibility_lift_trace_identities_and_valuation_bounds (N := D * 1) (N' := M * D) ⟨M, by ring⟩ (by positivity) (B *ᵥ indicator_index p.1)
    rw [← scaled_matrix_vector_product B index_three, identity_coeff_at_index] at e2
    obtain ⟨a₃, g_inverse_lipschitz⟩ := divisibility_lift_trace_identities_and_valuation_bounds (N := D * (M * D)) ⟨2, by ring⟩ triangular_action_conditions (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) *ᵥ (a₁ + a₂))
    rw [← scaled_matrix_vector_product _ analytic_zeta_polynomial_dependence_result] at g_inverse_lipschitz
    have eventually_property_c_at_top : apply_group_element_at_index (M * D) a₁ + apply_group_element_at_index (M * D) a₂ = toR γ *ᵥ apply_group_element_at_index (2 * M * D ^ 2) a₃ := by
      rw [← g_inverse_lipschitz, mulVec_mulVec, eta2_over_eta3_cubed, one_mulVec, scaling_additive_bilinear_form_shift_operator]
    choose x' hx using fun m => divisibility_lift_trace_identities_and_valuation_bounds (N := 2 * D ^ 2) ⟨M, by ring⟩ triangular_action_conditions (x m)
    have sh := theta_shift_transformation_trace_identities_and_valuation_bounds (mobius_transform_matrix_quadratic_form_bounds γ (delta_i T)) (apply_group_element_at_index (M * D) a₁) (map_to_real_x b) (toR γ * abs_ev T) (at_5 T + real_cast_bound_at_level (map_to_real_x s)) (indicator_index p.1)
    rw [e2, eventually_property_c_at_top, lower_tail_eq_indicator_icio _ (_ *ᵥ _), ← mulVec_mulVec, ← mulVec_add, quadratic_form_additivity_trace_identities_and_valuation_bounds (at_5 T) (real_cast_bound_at_level (map_to_real_x s)), add_div, s0,
      matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.exp_addition_formula] at sh
    have fin : σ / ϑ * co M (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance γ b s) T) p = ∑ m, ex ((-alternating_form (apply_group_element_at_index (M * D) a₁) (apply_group_element_at_index (M * D) a₂) / 2 : ℝ) : ℂ) *
        (ex ((indicator_index p.1 ⬝ᵥ S *ᵥ indicator_index p.1 : ℤ) / (2 * D : ℕ)) * (ex (n m / (8 * D ^ 4 : ℕ)) *
          (ex ((-alternating_form (apply_group_element_at_index (2 * M * D ^ 2) (x' m)) (apply_group_element_at_index (2 * M * D ^ 2) a₃) / 2 : ℝ) : ℂ) *
            (smul_linear_map T (apply_group_element_at_index (2 * M * D ^ 2) (x' m + a₃)) (indicator_index p.1) / ϑ)))) := by
      have submonoid_element_is_nonsingular : real_cast_bound_at_level (map_to_real_x s + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (toR γ * abs_ev T)) =
          real_cast_bound_at_level (map_to_real_x s) + real_cast_bound_at_level ((2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (toR γ * abs_ev T)) := Matrix.map_add _ Complex.ofReal_add _ _
      rw [co_decomposition_formula E M m', smul_linear_map, t1, t2, sum_bounded_by_next_growth, e1, submonoid_element_is_nonsingular, ← add_assoc]
      refine (congrArg (σ / ϑ * ·) sh).trans ?_
      have matrix_right_inverse := congrArg (· * (ex ((-alternating_form (apply_group_element_at_index (M * D) a₁) (apply_group_element_at_index (M * D) a₂) / 2 : ℝ) : ℂ) *
        ex ((-alternating_form (toR γ *ᵥ apply_group_element_at_index (2 * M * D ^ 2) a₃) (toR γ *ᵥ abs_ev T *ᵥ evaluate_over_D (indicator_index p.1)) / 2 : ℝ) : ℂ) *
        (ex (zeta_first_n_coords (at_5 T) (indicator_index p.1) / 2) * ex ((indicator_index p.1 ⬝ᵥ S *ᵥ indicator_index p.1 : ℤ) / (2 * D : ℕ))) / ϑ))
        (key (apply_group_element_at_index (2 * M * D ^ 2) a₃ + abs_ev T *ᵥ evaluate_over_D (indicator_index p.1)))
      simp only [Finset.sum_mul] at matrix_right_inverse
      refine Eq.trans (by ring) (matrix_right_inverse.trans (Finset.sum_congr rfl fun m _ => ?_))
      have exp_decay_factor : theta_series_lie_algebra.exp_decay_factor (n m / (8 * D ^ 4)) = ex (n m / (8 * D ^ 4 : ℕ)) := by push_cast; rfl
      have := sum_compat (delta_i T) (apply_group_element_at_index (2 * M * D ^ 2) (x' m)) (abs_ev T *ᵥ evaluate_over_D (indicator_index p.1)) (apply_group_element_at_index (2 * M * D ^ 2) a₃) g2
      rw [exp_decay_factor, hx, smul_linear_map, scaling_additive_bilinear_form_shift_operator, ← zeta_first_n_coords]
      linear_combination (ex ((-alternating_form (apply_group_element_at_index (M * D) a₁) (apply_group_element_at_index (M * D) a₂) / 2 : ℝ) : ℂ) * ex (n m / (8 * D ^ 4 : ℕ)) *
        (ex (zeta_first_n_coords (at_5 T) (indicator_index p.1) / 2) * ex ((indicator_index p.1 ⬝ᵥ S *ᵥ indicator_index p.1 : ℤ) / (2 * D : ℕ))) / ϑ) * this
    rw [fin]
    exact base_change_data.height_sum_le_bounded_arithmetic_instances_3 _ fun m => base_change_data.factorization_exponent_stability_result N2 conditional_vector_map (by
      rw [show 2 * (2 * M * D ^ 2) ^ 2 = 2 * (M * D) ^ 2 * (4 * D ^ 2) by ring, pow_mul, exponential_root_of_unity_trace_identities_and_valuation_bounds (by positivity),
        one_pow]) (base_change_data.factorization_exponent_stability_result N2 conditional_vector_map (root_of_unity_power_trace_identities_and_valuation_bounds_3 ⟨4 * M ^ 2 * D ^ 3, by ring⟩ N2 _) (base_change_data.factorization_exponent_stability_result N2 conditional_vector_map
          (root_of_unity_power_trace_identities_and_valuation_bounds_3 ⟨M ^ 2, by ring⟩ N2 _) (base_change_data.factorization_exponent_stability_result N2 conditional_vector_map (exponential_root_of_unity_trace_identities_and_valuation_bounds triangular_action_conditions _ _)
            (ok _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))))
  have := conditional_select.2.1
  obtain ⟨al, h_is_algebraic_6⟩ := linear_form_nonzero_image h0 (ne T hT) conditional_select.2.2.2
  have p0 := norm_nonneg_trace_identities_and_valuation_bounds h0 al
  have p1 := conjugate_norm_bound_trace_identities_and_valuation_bounds h0 h1 al h_is_algebraic_6
  have D1 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have extract_witness_from_existential_bounded_field_degree_framework := (b₁ (D + 2) (by linarith)).2
  have q_bracket_bound : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by
    push_cast; gcongr; linarith
  have pm_identity : ((Finset.univ : Finset (fin_g_coproduct g → Fin (2 * D))).card : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (fin_g_coproduct g) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr; linarith
  generalize c * (r ^ 2 + 1) = e at ht extract_witness_from_existential_bounded_field_degree_framework
  rw [Nat.cast_add] at ht
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at extract_witness_from_existential_bounded_field_degree_framework
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have kappa_injective : (0 : ℝ) ≤ Fintype.card (coefficient_sum_type g r M) := Nat.cast_nonneg _
  have ev_negation_identity : (0 : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (fin_g_coproduct g) := by positivity
  have four_arg_typed_product : (0 : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by positivity
  refine ⟨k', le, seminorm_vanishes_on_j.trans (Nat.mul_le_mul_left _ ?_), ⟨m', fd, le conditional_select.2.2.1, norm_of_matrix_mul_vec⟩, ?_⟩
  · have : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ (D + 2) ^ c₁ := q_bracket_bound.trans (le_trans (le_add_of_nonneg_right (by positivity)) extract_witness_from_existential_bounded_field_degree_framework)
    exact_mod_cast this
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right extract_witness_from_existential_bounded_field_degree_framework (by linarith))
    have := mul_le_mul_of_nonneg_left (one_point_weighted_sum_probabilistic_independence_bounds.trans (add_le_add le_rfl p1)) e0
    nlinarith [mul_nonneg ev_negation_identity p0, mul_nonneg four_arg_typed_product p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0, mul_nonneg e0 kappa_injective]

end theta_series_lie_algebra.valuation_gauss_sum_transcendence
