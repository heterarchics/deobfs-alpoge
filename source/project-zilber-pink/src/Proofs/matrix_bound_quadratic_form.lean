import Proofs.block_diagonal_quotient_map
import Proofs.translate_growth_bounds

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
theorem big_o_mul_continuous_at (t : 2 ≤ T) {p q r : Type} [Fintype q] {A : Matrix p q ℝ} {B : Matrix q r ℝ} {ν i : ℕ} {β : ℝ} (l : Fintype.card q ≤ ν)
    (a : abs_val_le_pow A (T ^ i)) (b : abs_val_le_pow B β) (z : 0 ≤ β) : abs_val_le_pow (A * B) (T ^ (ν + i) * β) := fun j k =>
  (a.mul b j k).trans (mul_le_mul_of_nonneg_right (product_le_pow_sum t (nat_le_pow_main_reduction_assembly l t) le_rfl (by positivity)) z)
theorem submatrix_bound_from_full (t : 2 ≤ T) {p q : Type} {A : Matrix p q ℝ} {N n i : ℕ} (l : N ≤ n) (a : abs_val_le_pow A (T ^ i)) :
    abs_val_le_pow (t_pow_r_eq (Fin N) A) (T ^ (i * n)) := fun j k => (a.t_pow_r_eq j k).trans (by
  rw [← pow_mul, Fintype.card_fin]
  exact computable_pred_nat_le_computable_function_closure_5 t (Nat.mul_le_mul_left _ l))
theorem matrix_eq_entrywise (A : sq_matrix D.n ℝ) (i j : Fin D.n) : (gl_int_to_matrix_R ℝ P⁻¹ * A) i j = (fin2_to_int_embedding P).repr (A *ᵥ Pi.single j 1) i := by
  rw [lattice_basis_repr_eq_inv_mulVec, mulVec_mulVec, mulVec_single_one]
  rfl
theorem neg_j_times_tau (e : D.real_quadratic_operator x = F'ᵀ * F') (v : vec_2 D.n ℝ) : 𝐐[D, x] v v = (F' *ᵥ v) ⬝ᵥ F' *ᵥ v := by
  rw [N.special_point_condition.twisted_bilinear_form_eval, e, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem one_is_bounded_ratio (u : F * F' = 1) (e : D.real_quadratic_operator x = F'ᵀ * F') (j : Fin D.n) : 𝐐[D, x] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1 := by
  rw [neg_j_times_tau e, mulVec_mulVec, mul_eq_one_comm.1 u, one_mulVec, single_dotProduct, one_mul, Pi.single_eq_same]
theorem scaled_matrix_bound (s : bounded_quadratic_form_condition_main_reduction_assembly D x P T) (e : D.real_quadratic_operator x = F'ᵀ * F') : abs_val_le_pow (F' * gl_int_to_matrix_R ℝ P) (T ^ 1) := fun i j => ad_orthogonality s.2.1 (le_trans (by
  rw [neg_j_times_tau e, basis_vector_as_matrix_times_standard_basis, mulVec_mulVec, mulVec_single_one, sq]
  exact Finset.single_le_sum (f := fun i => (F' * gl_int_to_matrix_R ℝ P) i j * (F' * gl_int_to_matrix_R ℝ P) i j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
    (s.one_2 j)) le_rfl
theorem height_inv_le (R : Type) [CommRing R] (N : ℕ) (γ : gl_int D.n) : t_pow_r_eq (Fin N) (γ.1.map (Int.castRingHom R)) *
    t_pow_r_eq (Fin N) (γ⁻¹.1.map (Int.castRingHom R)) = 1 := (constant_kronecker_product_multiplicative _ _).symm.trans ((congrArg _ (gl_int_to_matrix_R_inv γ).1).trans C_ratio_one)
theorem P_cast_injective_on_matrices {d N : ℕ} {W : Matrix (Fin d) (Fin N → Fin D.n) ℤ} (h : Function.Injective (W.map (Int.castRingHom ℂ)).vecMul)
    (γ : gl_int D.n) : Function.Injective ((W * t_pow_r_eq (Fin N) γ.1).map (Int.castRingHom ℂ)).vecMul := fun u v e => h (by
  simpa only [Matrix.map_mul, coefficient_map_commutes, vecMul_vecMul, Matrix.mul_assoc, height_inv_le, Matrix.mul_one] using
    congrArg (· ᵥ* t_pow_r_eq (Fin N) (γ⁻¹.1.map (Int.castRingHom ℂ))) e)
theorem uniform_quadratic_bound (D : data_bundle_almost_complex_lattice_automorphic) : ∃ C : ℝ, 1 ≤ C ∧ ∀ u ∈ D.X, bounded_quadratic_form_condition_main_reduction_assembly D u 1 (C * (1 + ‖u‖) ^ 2) ∧ 1 + coercion_difference D D.y₀ u ≤ C * (1 + ‖u‖) ^ 2 := by
  have C := matrix_entry_bound_conjTranspose (zero_mem_V (D := D))
  obtain ⟨A, mem_A_zero_iff, hA⟩ : ∃ A, 0 ≤ A ∧ ∀ i, 𝐐[D, D.y₀] (fin2_to_int_embedding 1 i) (fin2_to_int_embedding 1 i) ≤ A := ⟨_, Finset.sum_nonneg fun _ _ => C.twisted_form_nonneg _, fun i =>
    Finset.single_le_sum (f := fun i => 𝐐[D, D.y₀] (fin2_to_int_embedding 1 i) (fin2_to_int_embedding 1 i)) (fun _ _ => C.twisted_form_nonneg _) (Finset.mem_univ i)⟩
  obtain ⟨α, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ : ∃ α : ℝ, 1 ≤ α ∧ A ≤ α ∧ D.n ≤ α ∧ D.n ^ 2 * A ≤ α :=
    ⟨max (max 1 A) (max D.n (D.n ^ 2 * A)), by simp, by simp, by simp, by simp⟩
  refine ⟨5 * α ^ 2, by nlinarith, fun u m => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (1 + ‖u‖) ^ 2 := ⟨_, rfl⟩
  have s1 : 1 ≤ s := hs ▸ one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have k := Q_leq_hom_subgroup (P := 1) (v := u) (A := s * A) zero_mem_V fun i => mul_le_mul (by
    rw [lattice_basis_repr_eq_inv_mulVec, inv_one, show gl_int_to_matrix_R ℝ (1 : gl_int D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec, hs, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm u i).trans (le_add_of_nonneg_left zero_le_one)) 2) (hA i) (C.twisted_form_nonneg _)
      (by linarith)
  replace k := k.trans ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left a_le_t_minus_invR_times_J_with_Q (by linarith)))
  have matrix_right_inverse : α ≤ s * α := le_mul_of_one_le_left (by linarith) s1
  have matrix_left_inverse : s * α ≤ s * α * α := le_mul_of_one_le_right (by linarith) a1
  rw [← hs, coercion_difference, quadratic_form_equals_bilinear]
  exact ⟨⟨m, by linarith, fun i => (swap_sum_components C u _).trans ((mul_le_mul (show _ ≤ 1 + 2 * (s * α) by linarith) ((hA i).trans a2)
    (C.twisted_form_nonneg _) (by linarith)).trans (by linarith))⟩, by linarith [C.f_subadditivity_property u D.y₀, quadratic_form_bound_on_lattice D.mem]⟩

theorem existence_of_kernel_matrix (z : bounded_rational_solution_existence_bounded_complex_field_properties) (n ν j : ℕ) : ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) (T N m : ℕ) x P (u : Fin m → vec_2 D.n ℤ), D.n ≤ n → N ≤ n →
    Fintype.card (Fin N → Fin D.n) ≤ ν → bounded_quadratic_form_condition_main_reduction_assembly D x P T → (∀ i, evaluation_norm_bound D x (int_to_real_matrix_map (u i)) ≤ T ^ j) →
    ∃ (d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ), d ≤ ν ∧ abs_val_le_pow (W.map (Int.castRingHom ℝ) * t_pow_r_eq (Fin N) (gl_int_to_matrix_R ℝ P)) (T ^ c) ∧
      (∀ e : Fin m × vec_2 D.n ℤ, W * approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.L (Fin N) ℤ (u e.1) e.2 = 0) ∧ Function.Injective (W.map (Int.castRingHom ℂ)).vecMul ∧
      ∀ w, (∀ e : Fin m × vec_2 D.n ℤ, w ᵥ* (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.L (Fin N) ℤ (u e.1) e.2).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ) := by
  obtain ⟨c, z⟩ := kernel_matrix_existence_matrix_norm_approximation z ν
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

theorem index_type_constructor (nu : ackermann_growth_bounds_3) (n ν c : ℕ) : ∃ a e : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) (T : ℝ) x P (N d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℝ),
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

theorem final_property (cn : image_density_property) (submatrix_2 : domain_structural_conditions) (M : ℕ) {g : sq_matrix D.n ℂ} {C : ℝ} {c k : ℕ} (h : nat_le_mul_bound g C c) (hk : 2 * c + 2 ≤ k) :
    ∃ (ι : Type) (γ : ι → gl_int D.n) (i₁ : ι), (∀ i, γ i ∈ D.tag_of M) ∧ (∀ i j, D.twisted_determinant (g * integer_cast_bound_at_level D (γ i)) = D.twisted_determinant (g * integer_cast_bound_at_level D (γ j)) → i = j) ∧
      D.symplectic_change_of_basis M k (fun y => ∑' i, 1 / D.twisted_determinant (g * integer_cast_bound_at_level D (γ i)) y ^ k) ∧ ∀ y ∈ D.X, D.twisted_determinant (g * integer_cast_bound_at_level D (γ i₁)) y = D.twisted_determinant g y ∧
        Summable fun i => ‖1 / D.twisted_determinant (g * integer_cast_bound_at_level D (γ i)) y ^ k‖ := by
  choose γ hγ eγ using fun φ : separating_model_data M g => φ.2
  have ia := fun δ (h : δ ∈ D.tag_of M) => (((field_property_instance D M).1 δ).1 h).1
  have ev : ∀ i y (hy : y ∈ D.X), D.twisted_determinant (g * integer_cast_bound_at_level D (γ i)) y = i.1 ⟨y, hy⟩ := fun i y hy => (congrFun (eγ i) ⟨y, hy⟩).symm
  have co := fun δ h y hy => (cn D).1 _ (gamma_decomposition_galois_analytic_approximation (ia δ h)).1 y hy _ ((gamma_decomposition_galois_analytic_approximation (ia δ h)).2.2 y hy)
  have am := fun δ h y hy => ((gamma_decomposition_galois_analytic_approximation (ia δ h)).2.2 y hy).1
  obtain ⟨s1, s2⟩ := submatrix_2 D _ (fun i => g * integer_cast_bound_at_level D (γ i)) (fun _ _ => 1) (max C 1) c
    (fun _ => ⟨fun _ => 1, differentiableOn_const _, fun _ _ => rfl⟩) (fun y hy => ⟨fun i =>
      ⟨((h y hy).1 _ (ia _ (hγ i))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (norm_nonneg _)), norm_one.le.trans (one_le_mul_of_one_le_of_one_le (le_max_right _ _)
          (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_right (norm_nonneg _)))))⟩, fun T hT s hs => by
      have := (h y hy).2 T hT (s.map (Function.Embedding.subtype _)) fun φ hφ => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hφ
        exact ⟨_, ia _ (hγ i), eγ i, hs i hi⟩
      rw [Finset.card_map] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩) k hk
  refine ⟨_, γ, ⟨_, 1, one_mem _, rfl⟩, hγ, fun i j e => Subtype.ext (funext fun x => by rw [← ev _ x.1 x.2, ← ev _ x.1 x.2, e]),
    ⟨s1, fun δ hδ y hy => ?_⟩, fun y hy => ⟨(ev _ y hy).trans (congrArg (D.twisted_determinant · y) (by rw [one_translate_growth_bounds, mul_one])),
      (s2 {y} (Set.singleton_subset_iff.2 hy) isCompact_singleton 1 one_pos).elim fun _ h => (h y rfl).1⟩⟩
  obtain ⟨r, int_to_real_add_hom⟩ : ∃ r : ∀ δ ∈ D.tag_of M, separating_model_data M g → separating_model_data M g, ∀ δ h i, ∀ x ∈ D.X,
      D.twisted_determinant (g * integer_cast_bound_at_level D (γ (r δ h i))) x = D.twisted_determinant (g * integer_cast_bound_at_level D (γ i * δ)) x :=
    ⟨fun δ h i => ⟨_, γ i * δ, mul_mem (hγ i) h, rfl⟩, fun δ h i x hx => ev _ x hx⟩
  have rr : ∀ δ δ' h h', δ * δ' = 1 → ∀ i, r δ' h' (r δ h i) = i := fun δ δ' h h' e i => Subtype.ext (funext fun x => by
    rw [← ev _ x.1 x.2, ← ev _ x.1 x.2, int_to_real_add_hom _ _ _ _ x.2, mul_bound_bounded_arithmetic_instances_2, ← mul_assoc, (co δ' h' _ x.2).2.1, int_to_real_add_hom _ _ _ _ (am δ' h' _ x.2),
      ← (co δ' h' _ x.2).2.1, mul_assoc, ← mul_bound_bounded_arithmetic_instances_2, mul_assoc, e, mul_one])
  show ∑' i, 1 / D.twisted_determinant (g * integer_cast_bound_at_level D (γ i)) (multiplicative_action_instance δ y) ^ k = D.twisted_determinant (integer_cast_bound_at_level D δ) y ^ k * ∑' i, 1 / D.twisted_determinant (g * integer_cast_bound_at_level D (γ i)) y ^ k
  rw [← (Equiv.mk (r δ hδ) (r δ⁻¹ (inv_mem hδ)) (rr _ _ _ _ (mul_inv_cancel _)) (rr _ _ _ _ (inv_mul_cancel _))).tsum_eq
    fun i => 1 / D.twisted_determinant (g * integer_cast_bound_at_level D (γ i)) y ^ k, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [Equiv.coe_fn_mk, int_to_real_add_hom _ _ _ _ hy, mul_bound_bounded_arithmetic_instances_2, ← mul_assoc, (co δ hδ y hy).2.1, mul_pow, one_div, one_div, mul_inv,
    mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ (co δ hδ y hy).1), mul_one]

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G.I
