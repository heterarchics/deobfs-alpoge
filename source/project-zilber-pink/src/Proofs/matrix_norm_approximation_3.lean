import Proofs.matrix_bound_quadratic_form
import Proofs.free_lattice_comm_instances
import Proofs.growth_bound_predicates_2
import Proofs.integer_nullspace_bound
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
local instance (priority := 500) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.inst_flat_instance {Sₜ shift_le_out_inst} {h_index_type : Type} {h_weight_fn : h_index_type → ℝ} {n : h_index_type → ℕ} [shift_le_inst : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_commuting_family h_weight_fn fun flat_instance_shift => delta% almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.exp_decay_factor (n flat_instance_shift)) shift_le_out_inst] : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_commuting_family h_weight_fn fun flat_instance_shift => almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.exp_decay_factor (n flat_instance_shift)) shift_le_out_inst := shift_le_inst
local instance fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.inst_shift_le_2 {Sₜ shift_le_out_inst} {n : ℕ} [shift_le_inst : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (delta% almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.exp_decay_factor n)) shift_le_out_inst] : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.exp_decay_factor n)) shift_le_out_inst := shift_le_inst
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G.I
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U Filter Topology
open W (height_growth_structure p_adic_norm_formula irreducibility_and_nonzero)
open NormedSpace (exp)
open N.special_point_condition (iterate_f_bound witt_vector_twist witt_index_inl)
open scoped N.special_point_condition
open Complex hiding exp
open P (zero_mem_V gamma_decomposition_galois_analytic_approximation)
open B (nat_le_mul_bound separating_model_data mul_bound_bounded_arithmetic_instances_2 one_translate_growth_bounds)
variable {D : data_bundle_almost_complex_lattice_automorphic} {T : ℝ} {x : vec_2 D.n ℝ} {P : gl_int D.n} {F F' : sq_matrix D.n ℝ}
theorem matrix_factorization_bound_matrix_norm_approximation (z : bounded_integer_orthogonality_property) (n ν j : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds ν).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds j))) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 10) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => ∀ (D : data_bundle_almost_complex_lattice_automorphic) (T N m : ℕ) x P (u : Fin m → vec_2 D.n ℤ), D.n ≤ n → N ≤ n →
    Fintype.card (Fin N → Fin D.n) ≤ ν → bounded_quadratic_form_condition_main_reduction_assembly D x P T → (∀ i, evaluation_norm_bound D x (int_to_real_matrix_map (u i)) ≤ T ^ j) →
    ∃ (d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ), d ≤ ν ∧ abs_val_le_pow (W.map (Int.castRingHom ℝ) * t_pow_r_eq (Fin N) (gl_int_to_matrix_R ℝ P)) (T ^ c) ∧
      (∀ e : Fin m × vec_2 D.n ℤ, W * approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.L (Fin N) ℤ (u e.1) e.2 = 0) ∧ Function.Injective (W.map (Int.castRingHom ℂ)).vecMul ∧
      ∀ w, (∀ e : Fin m × vec_2 D.n ℤ, w ᵥ* (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.L (Fin N) ℤ (u e.1) e.2).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ) := by
  obtain ⟨c, z⟩ := integer_matrix_nullspace_existence z ν
  refine ⟨(n + (j + 1 + 1 + exp_decay_factor n) + 1 + 1 + 1) * c, fun D T N m x P u l l' l'' s q => ?_⟩
  have t := s.2.1
  have C := matrix_entry_bound_conjTranspose s.1
  obtain ⟨d, W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen, h_val_eq_max⟩ := z _ _ (fun e : Fin m × Fin D.n => t_pow_r_eq (Fin N) P⁻¹.1 *
      (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.L (Fin N) ℤ (u e.1) (P.1ᵀ e.2) * t_pow_r_eq (Fin N) P.1)) (T ^ (n + (j + 1 + 1 + exp_decay_factor n) + 1 + 1)) l'' fun e I J => by
    have k := product_le_pow_sum t (quadratic_form_equals_bilinear x _ ▸ q e.1) (s.one_2 e.2) (C.twisted_form_nonneg _)
    have matrix_right_inverse := property_scales_by_card (κ := Fin N) (X := gl_int_to_matrix_R ℝ P⁻¹ * (ad D.L ℝ ⁅int_to_real_matrix_map (u e.1), fin2_to_int_embedding P e.2⁆ * gl_int_to_matrix_R ℝ P)) (fun a b => ad_orthogonality t (by
      rw [matrix_eq_entrywise, ← mulVec_mulVec, ← basis_vector_as_matrix_times_standard_basis]
      exact s.restrict_upper l ((C.has_transition _ _).trans (product_le_pow_sum t ((C.has_transition _ _).trans k) (s.one_2 b) (C.twisted_form_nonneg _))) a) le_rfl) I J
    replace matrix_right_inverse := matrix_right_inverse.trans (product_le_pow_sum t (nat_le_pow_main_reduction_assembly ((Fintype.card_fin N).trans_le l') t) le_rfl (by positivity))
    have matrix_left_inverse := (mul_le_of_le_one_right (abs_nonneg _) (identity_satisfies_property_matrix_norm_approximation I J)).trans (ad_orthogonality t (j := n + (j + 1 + 1 + exp_decay_factor n) + 1) ((C.real_inner_product_compatibility _ _).trans k)
      (by omega))
    have r : ∀ v : vec_2 D.n ℤ, Int.castRingHom ℝ ∘ v = int_to_real_matrix_map v := fun v => funext fun i => (coe_vec_apply_eq v i).symm
    rw [← Int.cast_le (R := ℝ), Int.cast_abs, Int.cast_natCast, Nat.cast_pow]
    change |(Matrix.map _ (Int.castRingHom ℝ)) I J| ≤ _
    rw [Matrix.map_mul, Matrix.map_mul, coefficient_map_commutes, coefficient_map_commutes, poly_product_map_compat, r, r, ← basis_vector_as_transpose_row, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition, LinearMap.mk₂_apply, add_mul, smul_mul_assoc,
      smul_mul_assoc, one_mul, ← kronecker_derivative_intertwining (g := P.1.map (Int.castRingHom ℝ)) (x' := ad D.L ℝ (_ *ᵥ _)) ((mul_assoc _ _ _).symm.trans
        ((congrArg (· * _) (gl_int_to_matrix_R_inv P).1).trans (one_mul _))), mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc,
      mul_eq_one_comm.1 (height_inv_le ℝ N P), one_mul, two_smul]
    exact (abs_add_le _ _).trans (sum_le_pow_succ t ((abs_add_le _ _).trans (sum_le_pow_succ t matrix_right_inverse matrix_right_inverse)) ((abs_mul _ _).trans_le matrix_left_inverse))
  have i_two_ge_one : t_pow_r_eq (Fin N) P.1 * t_pow_r_eq (Fin N) P⁻¹.1 = 1 := by rw [← constant_kronecker_product_multiplicative, P.mul_inv, C_ratio_one]
  refine ⟨d, W * t_pow_r_eq (Fin N) P⁻¹.1, w_of_EE_identity, fun a b => ?_, fun e => ?_, P_cast_injective_on_matrices W_Ex_zero_if_EE_eigen _, fun w k => ?_⟩
  · rw [Matrix.map_mul, coefficient_map_commutes, Matrix.mul_assoc, show _ * t_pow_r_eq (Fin N) (gl_int_to_matrix_R ℝ P) = 1 from height_inv_le ℝ N P⁻¹, Matrix.mul_one, pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (sum_le_pow_succ t le_rfl (t.trans (le_self_pow₀ (by linarith) (by omega)))) c)
    rw [map_apply, eq_intCast]
    exact_mod_cast w_of_WEx_identity a b
  · rw [← one_mulVec e.2, ← P.mul_inv, ← mulVec_mulVec, ← vecMul_transpose, vecMul_eq_sum, map_sum, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrArg (· * t_pow_r_eq (Fin N) P⁻¹.1) (W_cubed_zero (e.1, i))
    simp only [Matrix.mul_assoc, i_two_ge_one, mul_one, Matrix.zero_mul] at this
    rw [map_smul, Matrix.mul_smul, Matrix.mul_assoc, this, smul_zero]
  obtain ⟨v, boolean_component_weight⟩ := h_val_eq_max (w ᵥ* t_pow_r_eq (Fin N) (P.1.map (Int.castRingHom ℂ))) fun e => by
    rw [Matrix.map_mul, Matrix.map_mul, coefficient_map_commutes, vecMul_vecMul, ← mul_assoc, height_inv_le, one_mul, ← vecMul_vecMul, k (e.1, _), zero_vecMul]
  exact ⟨v, by rw [Matrix.map_mul, coefficient_map_commutes, ← vecMul_vecMul, ← boolean_component_weight, vecMul_vecMul, height_inv_le, vecMul_one]⟩
theorem inductive_matrix_norm_estimate (nu : metric_dominations_property) (n ν c : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds ν).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds c))) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 9) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (a : ℕ) => fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds ν).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds c))) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 9) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (e : ℕ) => ∀ (D : data_bundle_almost_complex_lattice_automorphic) (T : ℝ) x P (N d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℝ),
    D.n ≤ n → N ≤ n → Fintype.card (Fin N → Fin D.n) ≤ ν → d ≤ ν → d ≠ 0 → bounded_quadratic_form_condition_main_reduction_assembly D x P T → abs_val_le_pow (W * t_pow_r_eq (Fin N) (gl_int_to_matrix_R ℝ P)) (T ^ c) →
    ∀ (Z : Matrix (Fin d) (Fin N → Fin D.n) ℤ) (F p k : sq_matrix D.n ℝ) (L : Matrix (Fin N → Fin D.n) (Fin N → Fin D.n) ℝ) (R : sq_matrix d ℂ) (ℓ σ j G : ℝ), ∀ y ∈ D.X,
      (∀ j, 𝐐[D, y] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1) → abs_val_le_pow L ℓ → 0 ≤ ℓ → 0 < G → 0 < σ → uniformly_expressible_family D p → uniformly_expressible_family D k → k *ᵥ y = x →
      R.det ^ 2 = 1 → Function.Injective (Z.map (Int.castRingHom ℂ)).vecMul →
      Z.map (Int.castRingHom ℝ) = σ • (W * t_pow_r_eq (Fin N) p * t_pow_r_eq (Fin N) F * L) →
      Z.map (Int.castRingHom ℂ) = (σ : ℂ) • (R * Matrix.map (W * t_pow_r_eq (Fin N) k * t_pow_r_eq (Fin N) F * L) ofRealHom) →
      j ^ 2 * matrix_determinant_diophantine_approximation.t_pow_r_eq D (p *ᵥ y) x = σ ^ 2 * G →
        T ≤ T ^ a * ℓ ^ 2 / G * j ^ 2 ∧ abs_val_le_pow (Z.map (Int.castRingHom ℝ)) ((T ^ a * ℓ ^ 2 / G * j ^ 2) ^ (e + 1)) := by
  obtain ⟨c₀, c0, nu⟩ := nu n
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, b = fun i => ν + (ν + c + i * n) := ⟨_, rfl⟩
  have h_eq_10 : ∀ i, fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (ν + (ν + c + i * n))) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (b i)) 0 := fun i => fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.eq (congrFun hb i)
  refine ⟨ν + b (exp_decay_factor n) + b (exp_decay_factor n) + ν.factorial + 1, b ((c₀ + 1 + 1) * c₀ + exp_decay_factor n),
    fun D T x P N d W l l1 choice_q_H_pi_bound m_divisible_by_three d0 s w Z F p k L R ℓ σ j G y m hF hL p_adic_prime_nonzero germ_at_zero h_prime_order ad_scaling_real_extended rk eval_poly_mv_at hR gamma_in_level3_implies e1 e2 g_inverse_lipschitz => ?_⟩
  have t := s.2.1
  have property_C_monotone : ∀ g (u : ℝ) i, uniformly_expressible_family D g → T ≤ u → (∀ j, 𝐐[D, g *ᵥ y] (mk_derivative_from_leibniz P j) (mk_derivative_from_leibniz P j) ≤ u ^ i) →
      abs_val_le_pow (W * t_pow_r_eq (Fin N) g * t_pow_r_eq (Fin N) F * L) (u ^ b i * ℓ) := fun g u i r v q => by
    have double_submodule_via_product := t.trans v
    have := big_o_mul_continuous_at double_submodule_via_product choice_q_H_pi_bound (fun a b => (w a b).trans (pow_le_pow_left₀ (by linarith) v c)) (submatrix_bound_from_full double_submodule_via_product l1 (A := gl_int_to_matrix_R ℝ P⁻¹ * (g * F))
      fun a b => ad_orthogonality double_submodule_via_product (by
        rw [matrix_eq_entrywise, ← mulVec_mulVec]
        exact (restrict_upper (r.2 y m) _ a).trans (by rw [quadratic_form_invariance_under_group r.1, hF, one_mul]; exact q a)) le_rfl) (by positivity)
    rw [← pow_add, Matrix.mul_assoc, ← constant_kronecker_product_multiplicative, ← mul_assoc, (gl_int_to_matrix_R_inv P).1, one_mul, constant_kronecker_product_multiplicative, ← Matrix.mul_assoc] at this
    exact hb ▸ big_o_mul_continuous_at double_submodule_via_product choice_q_H_pi_bound this hL p_adic_prime_nonzero
  have matrix_right_inverse := integer_matrix_scaling_lower_bound d0 Z gamma_in_level3_implies hR (property_C_monotone k T _ rk le_rfl (eval_poly_mv_at ▸ (s.dual_rep l).2)) e2
  have matrix_left_inverse := mul_le_mul_of_nonneg_left (product_le_pow_sum t (product_le_pow_sum t (product_le_pow_sum t (nat_le_pow_main_reduction_assembly choice_q_H_pi_bound t) (le_refl (T ^ b (exp_decay_factor n))) (by positivity))
    (le_refl (T ^ b (exp_decay_factor n))) (by positivity)) (nat_le_pow_main_reduction_assembly (Nat.factorial_le m_divisible_by_three) t) (by positivity)) (sq_nonneg (σ * ℓ))
  replace matrix_left_inverse := (matrix_right_inverse.trans_eq (by ring)).trans matrix_left_inverse
  obtain ⟨height_zero_real, r1, -, r2, -⟩ := nu D l _ (ad_scaling_real_extended.2 y m) x s.1
  have q0 : 0 ≤ coercion_difference D x (p *ᵥ y) := (quadratic_form_equals_bilinear _ _).ge.trans' ((matrix_entry_bound_conjTranspose s.1).twisted_form_nonneg _)
  have a1 : 1 ≤ T ^ (ν + b (exp_decay_factor n) + b (exp_decay_factor n) + ν.factorial) := one_le_pow₀ (by linarith)
  rw [pow_succ T]
  generalize T ^ (ν + b (exp_decay_factor n) + b (exp_decay_factor n) + ν.factorial) = A, matrix_determinant_diophantine_approximation.t_pow_r_eq D (p *ᵥ y) x = ρ, coercion_difference D x (p *ᵥ y) = δ at *
  obtain ⟨u, hu⟩ : ∃ u, u = A * T * ℓ ^ 2 / G * j ^ 2 := ⟨_, rfl⟩
  try have h_eq_10 := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.eq hu
  have unit_shift_lemma : u * ρ = T * ((σ * ℓ) ^ 2 * A) := by rw [hu, mul_assoc, g_inverse_lipschitz]; field_simp
  have pair_four_eq_neg_2 : u * ρ ≤ u := mul_le_of_le_one_right (by rw [hu]; positivity) ((le_mul_of_one_le_right height_zero_real.le
    (le_add_of_nonneg_right (by positivity))).trans r1)
  have K_difference_in_span : T ≤ u * ρ := unit_shift_lemma ▸ le_mul_of_one_le_right (by linarith) matrix_left_inverse
  have v := K_difference_in_span.trans pair_four_eq_neg_2
  have double_submodule_via_product := t.trans v
  have bounded_isotropic_set_cardinality : (σ * ℓ) ^ 2 ≤ u ^ 1 := by nlinarith [le_mul_of_one_le_right (sq_nonneg (σ * ℓ)) a1]
  have ackermann_7_realization : δ / c₀ ≤ u ^ 1 := le_of_mul_le_mul_left (by linarith) height_zero_real
  rw [div_le_iff₀' (Nat.cast_pos.2 c0)] at ackermann_7_realization
  have ackermann_8_realization := sum_le_pow_succ double_submodule_via_product (one_le_pow₀ (by linarith)) ((le_abs_self _).trans (ad_orthogonality double_submodule_via_product ((Real.sq_sqrt q0).trans_le (ackermann_7_realization.trans
    (product_le_pow_sum double_submodule_via_product (nat_le_pow_main_reduction_assembly le_rfl double_submodule_via_product) le_rfl (by positivity)))) le_rfl))
  rw [← hu, e1]
  refine ⟨v, fun a i => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h_prime_order]
  refine (mul_le_mul_of_nonneg_left (property_C_monotone p u _ ad_scaling_real_extended v (fun j => (quadratic_form_equals_bilinear _ _).ge.trans ((r2 _).trans (product_le_pow_sum double_submodule_via_product ((pow_le_pow_left₀
    (by positivity) ackermann_8_realization _).trans_eq (pow_mul _ _ _).symm) ((quadratic_form_equals_bilinear _ _).trans_le (((s.dual_rep l).2 j).trans (pow_le_pow_left₀ (by linarith) v _)))
      ((quadratic_form_equals_bilinear _ _).ge.trans' ((matrix_entry_bound_conjTranspose s.1).twisted_form_nonneg _))))) a i) h_prime_order.le).trans ((mul_left_comm _ _ _).trans_le ?_)
  exact product_le_pow_sum double_submodule_via_product le_rfl ((le_abs_self _).trans (ad_orthogonality double_submodule_via_product bounded_isotropic_set_cardinality le_rfl)) (by positivity)
end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G.I
