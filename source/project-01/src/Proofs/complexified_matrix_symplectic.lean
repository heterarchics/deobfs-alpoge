import Proofs.matrix_congruence_mod_reduction
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

theorem scaled_matrix_preserves_complex_bilinear_form {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) :
    ((D : ℂ)⁻¹ • relation_compose A)ᵀ * relation_compose Ω * ((D : ℂ)⁻¹ • relation_compose A) = relation_compose Ω := by
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← int_to_complex_matrix_transpose, ← map_mul, ← map_mul, hA, int_to_complex_matrix_smul,
    smul_smul, smul_smul]
  convert one_smul ℂ (relation_compose Ω); push_cast; field_simp
theorem symplectic_inverse_bound (h : complex_structure_matrix Ω) {a : Matrix ι ι ℂ} (ha : aᵀ * relation_compose Ω * a = relation_compose Ω) :
    (-(relation_compose Ω * aᵀ * relation_compose Ω)) * a = 1 ∧ a * (-(relation_compose Ω * aᵀ * relation_compose Ω)) = 1 := by
  have : (-(relation_compose Ω * aᵀ * relation_compose Ω)) * a = 1 := by
    rw [neg_mul, mul_assoc (relation_compose Ω), mul_assoc (relation_compose Ω), ha, ← map_mul, h.sq]; simp
  exact ⟨this, mul_eq_one_comm.1 this⟩
theorem complexification_injective_torus_fourier_theta_series {A B : Matrix ι ι ℤ} (h : relation_compose A = relation_compose B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℂ) = B i j)

theorem F_b_relation {χ₁ χ₂ chi_fn chi_two : (ι → ℤ) → ℂ} {J₁ J₂ J₁' j_matrix : Matrix ι ι ℝ} {hp_decomp h_witness_123 f_aux h_functional : (ι → ℂ) → ℂ}
    {u₁ sum_problem_instance_parameters : ℕ → Matrix ι ι ℤ} (D₁ : theta_structure_torus_fourier_theta_series Ω χ₁ J₁ hp_decomp) (D₂ : theta_structure_torus_fourier_theta_series Ω χ₂ J₂ h_witness_123) (D₁' : theta_structure_torus_fourier_theta_series Ω chi_fn J₁' f_aux)
    (D₂' : theta_structure_torus_fourier_theta_series Ω chi_two j_matrix h_functional) (h₁ : spectral_data_structure_torus_fourier_theta_series Ω σ hp_decomp f_aux u₁) (h₂ : spectral_data_structure_torus_fourier_theta_series Ω σ h_witness_123 h_functional sum_problem_instance_parameters)
    {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (left_kernel_of_one_minus_eps : mem_iterated_kernel_iff A * J₁ = J₂ * mem_iterated_kernel_iff A) :
    ∃ B : Matrix ι ι ℤ, Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω ∧ (∀ N, 0 < N → analytic_group_data N (sum_problem_instance_parameters N * A) (B * u₁ N)) ∧
      mem_iterated_kernel_iff B * J₁' = j_matrix * mem_iterated_kernel_iff B := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := scaled_matrix_preserves_complex_bilinear_form hD hA
  set a := (D : ℂ)⁻¹ • relation_compose A with matrix_det_norm_lower_bound
  set A' := -(Ω * Aᵀ * Ω) with hA'
  obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := symplectic_inverse_bound hF ha
  have h_matrix_identity_3 : -(relation_compose Ω * aᵀ * relation_compose Ω) = (D : ℂ)⁻¹ • relation_compose A' := by
    simp [matrix_det_norm_lower_bound, hA', int_to_complex_matrix_transpose]
  rw [h_matrix_identity_3] at choice_I2_lower_bound choice_alpha_exponential_bound
  have exp_cancel : A * A' = ((D : ℤ) ^ 2) • 1 := complexification_injective_torus_fourier_theta_series (by
    rw [map_mul, int_to_complex_matrix_smul, map_one, ← choice_alpha_exponential_bound, matrix_det_norm_lower_bound, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    convert (one_smul ℂ _).symm; push_cast; field_simp)
  set a' := (D : ℂ)⁻¹ • relation_compose A' with h_a_def
  have ha' : a'ᵀ * relation_compose Ω * a' = relation_compose Ω := by
    calc a'ᵀ * relation_compose Ω * a' = (a * a')ᵀ * relation_compose Ω * (a * a') := by
          conv_lhs => rw [← ha]
          rw [transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [choice_alpha_exponential_bound]; simp
  have a_sq_le_j : a * frobenius_power_apply J₁ = frobenius_power_apply J₂ * a := by
    rw [matrix_det_norm_lower_bound, smul_mul_assoc, mul_smul_comm, ← real_to_complex_after_int_to_real_eq_int_to_complex, ← map_mul, ← map_mul, left_kernel_of_one_minus_eps]
  have h_frobenius_comm : a' * frobenius_power_apply J₂ = frobenius_power_apply J₁ * a' := by
    rw [← mul_one (a' * _), ← choice_alpha_exponential_bound, ← mul_assoc, mul_assoc a', ← a_sq_le_j, ← mul_assoc, choice_I2_lower_bound, one_mul]
  have hp := D₂.proj (pullback_preserves_function_class_torus_fourier_theta_series ha' h_frobenius_comm D₁.c_prime_is_valid) (fun h => D₁.ne (funext fun y => by
      simpa [choice_I2_lower_bound] using congrFun h (a *ᵥ y))) hD (fun m => funext fun y => by
    have : a' *ᵥ mv_poly_zero_coeff (((2 * D : ℕ) : ℤ) • m) = mv_poly_zero_coeff (A' *ᵥ m + A' *ᵥ m) := by
      rw [int_vec_to_complex_smul, h_a_def, mulVec_smul, smul_mulVec, smul_smul, int_matrix_vec_mul_compat_complex, map_add, ← two_smul ℂ]
      congr 1; push_cast; field_simp
    rw [operator_composition_under_linear_map ha', this, D₁.law, D₁.chi_double_is_one, one_smul])
  obtain ⟨G, hG, N₀, hN₀, hrel⟩ := submodule_join_bound_rel_eq_N (Ω := Ω) (J' := J₁') (σ := σ) (u := u₁) (fun y => a *ᵥ y) (by
    rintro f ⟨x, hx, rfl⟩
    have hq : has_rational_scaling (a' *ᵥ x) := by rw [h_a_def, smul_mulVec]; exact (hx.mul _).map_div_2 hD
    convert h₁.l_function_satisfies_modular_property D₁' hq using 2
    rw [operator_composition_under_linear_map ha', mulVec_mulVec, choice_I2_lower_bound, one_mulVec]) hp
  obtain ⟨w₁, m₁, hw₁⟩ := h₁.inv_2 D₁'
  obtain ⟨w₂, m₂, hw₂⟩ := h₂.inv_2 D₂'
  obtain ⟨κ, hκ, ratio_le_sum_cross⟩ := h₂.val
  let b : ℕ → Matrix ι ι ℤ := fun N => sum_problem_instance_parameters N * A * w₁ N
  have zmod_cast_compatibility : ∀ N N', 0 < N' → N ∣ N' → analytic_group_data N (b N) (b N') := fun N N' h h' => congruent_mod_iff_zmod_eq.2 (by
    simp only [b, map_mul, congruent_mod_iff_zmod_eq.1 (h₂.zmod_cast_compatibility N N' h h'), congruent_mod_iff_zmod_eq.1 (m₁.zmod_cast_compatibility N N' h h')])
  have star : ∀ N N' : ℕ, N₀ ∣ N → 0 < N' → 2 * N ^ 2 ∣ N' → ∀ t, (N : ℂ) • t ∈ three_way_index_sum_type ι →
      κ * h_functional (relation_compose (b N') *ᵥ t) = G ((D : ℂ) • t) := fun N N' c1 c2 matrix_divisibility_implies_subspace_preservation t ht => by
    have h_diff_det : (N : ℂ) • (D : ℂ) • t ∈ three_way_index_sum_type ι := by rw [smul_comm]; exact nat_scalar_preserves_lattice D ht
    have e1 := (hrel N N' c1 c2 matrix_divisibility_implies_subspace_preservation _ (scalar_matrix_commute_lattice (w₁ N') h_diff_det)).1
    obtain ⟨v, hv', e⟩ := (congruent_mod_iff_zmod_eq.2 (by simpa using (hw₁ N' c2).2) : analytic_group_data N' (u₁ N' * w₁ N') 1).congruent_mod_implies_quadratic_form_approx_2N matrix_divisibility_implies_subspace_preservation h_diff_det
    rw [mulVec_mulVec _ (relation_compose (u₁ N')), ← map_mul, e, map_one, one_mulVec, (hrel N N' c1 c2 matrix_divisibility_implies_subspace_preservation _ h_diff_det).2 v hv'] at e1
    have e2 := ratio_le_sum_cross N N' c2 matrix_divisibility_implies_subspace_preservation _ (scalar_matrix_commute_lattice A (scalar_matrix_commute_lattice (w₁ N') ht))
    beta_reduce at e1
    rw [← e1, matrix_det_norm_lower_bound, smul_mulVec, mulVec_smul, mulVec_smul, inv_smul_smul₀ h0, e2]
    simp only [b, map_mul, mulVec_mulVec, mul_assoc]
  have h_continuous_on_5 := hG.1.1
  obtain ⟨B, hB⟩ := D₂'.matrix_content zmod_cast_compatibility (G := fun t => ‖G ((D : ℂ) • t)‖ / ‖κ‖) (by fun_prop)
    (by
      rintro t t' ⟨N, hN, ht⟩ ht' ⟨N₁, hN₁, hg⟩
      have c : 0 < 2 * (N * N₀) ^ 2 * N₁ := by positivity
      rw [← star (N * N₀) _ (Dvd.intro_left _ rfl) c (Dvd.intro _ rfl) t (divisor_scalar_preserves_lattice (Dvd.intro _ rfl) ht), norm_mul,
        ← D₂'.theta_norm_invariant (has_rational_scaling.mul ⟨N, hN, ht⟩ _).threshold_count (hg _ c (Dvd.intro_left _ rfl)), add_sub_cancel,
        mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hκ)])
    (by
      intro t' ht'
      obtain ⟨n, hn, hz⟩ := (ht'.map_div_2 hD).map_div_2 hD
      refine ⟨_, has_rational_scaling.mul ⟨n, hn, hz⟩ (u₁ n * A' * w₂ n), n, hn, fun N hN hd => ?_⟩
      have : analytic_group_data n (((D : ℤ) ^ 2) • 1) (b N * (u₁ n * A' * w₂ n)) := congruent_mod_iff_zmod_eq.2 (by
        rw [map_mul, ← congruent_mod_iff_zmod_eq.1 (zmod_cast_compatibility n N hN hd)]
        simp only [b, map_mul, mul_assoc]
        rw [← mul_assoc (sq_2 n (w₁ n)), (hw₁ n hn).1, one_mul, ← mul_assoc (sq_2 n A), ← map_mul _ A, exp_cancel, int_matrix_to_zmod_smul,
          map_one, smul_mul_assoc, mul_smul_comm, one_mul, (hw₂ n hn).2])
      obtain ⟨v, ratio_le_sum_cross, e⟩ := this.to_int_finsupp (e := 1) (N := n) (by simp) hz
      rw [int_to_complex_matrix_smul, map_one, smul_mulVec, one_mulVec, smul_smul, smul_smul] at e
      rw [mulVec_mulVec, ← map_mul]
      convert ratio_le_sum_cross using 1
      have h1 : ((((D : ℤ) ^ 2 : ℤ) : ℂ) * (D : ℂ)⁻¹ * (D : ℂ)⁻¹) = 1 := by push_cast; field_simp
      rw [h1, one_smul, Nat.cast_one, one_smul] at e
      rw [sub_eq_iff_eq_add']; exact e)
  have link : ∀ N, 0 < N → analytic_group_data N (sum_problem_instance_parameters N * A) (B * u₁ N) := fun N hN => congruent_mod_iff_zmod_eq.2 (by
    rw [map_mul _ B, congruent_mod_iff_zmod_eq.1 (hB N hN)]
    simp only [b, map_mul, mul_assoc, (hw₁ N hN).1, mul_one])
  have hBs : Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω := congruent_mod_all_implies_eq fun N hN => congruent_mod_iff_zmod_eq.2 (by
    obtain ⟨k₁, e₁, c₁⟩ := h₁.mul N hN
    obtain ⟨k₂, e₂, c₂⟩ := h₂.mul N hN
    have hk := exp_rational_eq_implies_zmod_eq hN (e₁.symm.trans e₂)
    rw [congruent_mod_iff_zmod_eq, map_mul, map_mul, int_matrix_to_zmod_transpose, int_matrix_to_zmod_smul] at c₁ c₂
    have c₃ := congrArg (sq_2 N) hA
    rw [map_mul, map_mul, int_matrix_to_zmod_transpose, int_matrix_to_zmod_smul] at c₃ ⊢
    rw [congruent_mod_iff_zmod_eq.1 (hB N hN)]
    simp only [b, map_mul]
    have c₄ := (hw₁ N hN).2
    generalize sq_2 N (u₁ N) = U at *
    generalize sq_2 N (sum_problem_instance_parameters N) = V at *
    generalize sq_2 N (w₁ N) = W at *
    generalize sq_2 N A = X at *
    generalize sq_2 N Ω = O at *
    calc (V * X * W)ᵀ * O * (V * X * W) = Wᵀ * (Xᵀ * (Vᵀ * O * V) * X) * W := by
          simp only [transpose_mul, mul_assoc]
      _ = Wᵀ * ((((D : ℤ) ^ 2 : ℤ) : ZMod N) • (Uᵀ * O * U)) * W := by
          rw [c₂, c₁, mul_smul_comm, smul_mul_assoc, c₃, hk, smul_comm]
      _ = (((D : ℤ) ^ 2 : ℤ) : ZMod N) • ((U * W)ᵀ * O * (U * W)) := by
          simp only [transpose_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]
      _ = _ := by rw [c₄]; simp)
  refine ⟨B, hBs, link, ?_⟩
  have hβ := scaled_matrix_preserves_complex_bilinear_form hD hBs
  set β := (D : ℂ)⁻¹ • relation_compose B with h_le_min
  have cubic_diophantine_bound_for_helper_fn : ∀ y, κ * h_functional (β *ᵥ y) = G y := by
    refine holomorphic_function.poly_eq_on_dense ((poly_const_torus_fourier_theta_series κ).mul (by simpa using D₂'.c_prime_is_valid.1.comp β.mulVecLin 0)) hG.1 fun y hy => ?_
    obtain ⟨N, hN, ht⟩ := hy.map_div_2 hD
    have ht' := divisor_scalar_preserves_lattice (Dvd.intro N₀ rfl) ht
    have c : 0 < 2 * (N * N₀) ^ 2 := by positivity
    obtain ⟨v, ratio_le_sum_cross, e⟩ := (hB _ c).congruent_mod_implies_quadratic_form_approx_2N dvd_rfl ht'
    rw [h_le_min, smul_mulVec, ← mulVec_smul, e, D₂'.affine_transform (scalar_matrix_commute_lattice _ ht') ratio_le_sum_cross,
      star _ _ (Dvd.intro_left _ rfl) c dvd_rfl _ ht', smul_inv_smul₀ h0]
  have h_trace_zero : ∀ p q, sigma_ratio Ω (relation_compose B *ᵥ (frobenius_power_apply J₁' *ᵥ p + I • p)) (frobenius_power_apply j_matrix *ᵥ q + I • q) = 0 := fun p q => by
    refine computable_binary_composition_computable_function_closure_5 hF D₂'.ne (fun c y => ?_) (D₂'.c_prime_is_valid.2 _ (J_action_eigenvalue_I D₂'.sq q))
    set v := (c * D) • (frobenius_power_apply J₁' *ᵥ p + I • p) with h_val_lt_one_9
    have e1 : c • relation_compose B *ᵥ (frobenius_power_apply J₁' *ᵥ p + I • p) = β *ᵥ v := by
      rw [h_le_min, h_val_lt_one_9, smul_mulVec, mulVec_smul, smul_smul]; congr 1; field_simp
    obtain ⟨z, rfl⟩ : ∃ z, y = β *ᵥ z := ⟨-(relation_compose Ω * βᵀ * relation_compose Ω) *ᵥ y, by rw [mulVec_mulVec, (symplectic_inverse_bound hF hβ).2, one_mulVec]⟩
    have e2 := hG.2 v (by rw [h_val_lt_one_9, mulVec_smul, J_action_eigenvalue_I D₁'.sq, smul_comm]) z
    rw [← cubic_diophantine_bound_for_helper_fn, ← cubic_diophantine_bound_for_helper_fn, mulVec_add, mul_left_comm] at e2
    rw [e1, mul_left_cancel₀ hκ e2, sesquilinear_form_matrix_transform, hβ]; rfl
  have sym_implies : mem_iterated_kernel_iff Ω * mem_iterated_kernel_iff Ω = -1 := by rw [← map_mul, hF.sq]; simp
  have h3 : (mem_iterated_kernel_iff B * J₁')ᵀ * mem_iterated_kernel_iff Ω + (mem_iterated_kernel_iff B)ᵀ * (mem_iterated_kernel_iff Ω * j_matrix) = 0 := by
    ext i j
    have := congrArg im (h_trace_zero (approximation_from_matrix_structure_homogeneous_approximation_4 (Pi.single i 1)) (approximation_from_matrix_structure_homogeneous_approximation_4 (Pi.single j 1)))
    rw [← real_to_complex_after_int_to_real_eq_int_to_complex B, mulVec_add, mulVec_smul] at this
    simp only [real_matrix_vec_mul_compat_complex, sesquilinear_form_add_left_torus_fourier_theta_series, sesquilinear_form_add_right_torus_fourier_theta_series, sesquilinear_form_smul_left_torus_fourier_theta_series, sesquilinear_form_smul_right, sigma_ratio, ← real_to_complex_after_int_to_real_eq_int_to_complex Ω, mulVec_add, mulVec_smul] at this
    simpa [dotProduct, approximation_from_matrix_structure_homogeneous_approximation_4, mul_apply, mulVec, Pi.single_apply, Finset.sum_add_distrib, add_comm, mul_comm] using this
  rw [eq_neg_of_add_eq_zero_right D₂'.sp, mul_neg, ← mul_assoc, ← transpose_mul, ← sub_eq_add_neg, ← sub_mul] at h3
  have h4 := congrArg (· * mem_iterated_kernel_iff Ω) h3
  simp only [mul_assoc, sym_implies, mul_neg, mul_one, zero_mul, neg_eq_zero, sub_eq_zero] at h4
  exact transpose_injective h4

variable {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ tiling_type w_theta : (ι → ℂ) → ℂ} {u u' : ℕ → Matrix ι ι ℤ}
theorem complexification_respects_scalar_mult (n : ℤ) (X : Matrix ι ι ℤ) : mem_iterated_kernel_iff (n • X) = (n : ℝ) • mem_iterated_kernel_iff X := by
  ext i j; rw [int_matrix_to_real_entry, Matrix.smul_apply, Matrix.smul_apply, int_matrix_to_real_entry]; simp
theorem nonsingular_matrix_complexification_is_unit {S : Matrix ι ι ℤ} (h : S.det ≠ 0) : IsUnit (mem_iterated_kernel_iff S) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, mem_iterated_kernel_iff, ← RingHom.map_det]; simpa using h
theorem existence_of_scaled_skew_adjoints (D₁ : theta_structure_torus_fourier_theta_series Ω χ J Θ) (D₁' : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u) {t : Matrix ι ι ℤ}
    (ht : tᵀ * Ω + Ω * t = 0) (left_kernel_of_one_minus_eps : mem_iterated_kernel_iff t * J = J * mem_iterated_kernel_iff t) : ∃ (Δ : ℤ) (T : Matrix ι ι ℤ), Δ ≠ 0 ∧
      (∀ N, 0 < N → analytic_group_data N (u N * (Δ • t)) (T * u N)) ∧ mem_iterated_kernel_iff T * J' = J' * mem_iterated_kernel_iff T := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 t.charpoly.roots.toFinset)
  simp only [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_roots t.charpoly_monic.ne_zero, not_or,
    Polynomial.IsRoot, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal] at hc
  obtain ⟨hc, hδ⟩ := hc
  set P := c • (1 : Matrix ι ι ℤ) + t with hP
  set Q := c • (1 : Matrix ι ι ℤ) - t with hQ
  have hD : 0 < Q.det.natAbs ^ 2 := by positivity
  have hD' : ((Q.det.natAbs ^ 2 : ℕ) : ℤ) = Q.det * Q.det := by push_cast; rw [sq_abs, sq]
  set D := Q.det.natAbs ^ 2
  set A := Q.det • (P * Q.adjugate) with hA
  have h_aeval_eq_13 : A * Q = (D : ℤ) • P := by
    rw [hA, smul_mul_assoc, mul_assoc, adjugate_mul, mul_smul_comm, mul_one, smul_smul, hD']
  have hPQ : Pᵀ * Ω * P = Qᵀ * Ω * Q := by
    simp only [hP, hQ, transpose_add, transpose_sub, transpose_smul, transpose_one, add_mul, mul_add, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, eq_neg_of_add_eq_zero_left ht]
    module
  have mv_polynomial_C_valid : mem_iterated_kernel_iff P * J = J * mem_iterated_kernel_iff P := by simp only [hP, map_add, complexification_respects_scalar_mult, map_one, add_mul, mul_add, left_kernel_of_one_minus_eps]; simp
  have box_theta_transform : mem_iterated_kernel_iff Q * J = J * mem_iterated_kernel_iff Q := by simp only [hQ, map_sub, complexification_respects_scalar_mult, map_one, sub_mul, mul_sub, left_kernel_of_one_minus_eps]; simp
  obtain ⟨B, -, hB, h_bound_cj⟩ := F_b_relation D₁ D₁ D₁' D₁' h h (A := A) hD (by
      calc Aᵀ * Ω * A = (Q.det * Q.det) • (Q.adjugateᵀ * (Pᵀ * Ω * P) * Q.adjugate) := by
            simp only [hA, transpose_smul, transpose_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        _ = (Q.det * Q.det) • ((Q * Q.adjugate)ᵀ * Ω * (Q * Q.adjugate)) := by
            rw [hPQ]; simp only [transpose_mul, mul_assoc]
        _ = _ := by
            simp only [mul_adjugate, transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
              mul_one, hD', sq])
    ((nonsingular_matrix_complexification_is_unit hδ).mul_right_cancel (by
      rw [mul_assoc, ← box_theta_transform, ← mul_assoc, mul_assoc J, ← map_mul, h_aeval_eq_13, complexification_respects_scalar_mult, smul_mul_assoc, mul_smul_comm, mv_polynomial_C_valid]))
  set S := (D : ℤ) • (1 : Matrix ι ι ℤ) + B with hS
  have hE : ∀ N, 0 < N → ((D : ℤ) : ZMod N) • (sq_2 N (u N) * ((c : ZMod N) • 1 + sq_2 N t)) =
      sq_2 N B * sq_2 N (u N) * ((c : ZMod N) • 1 - sq_2 N t) := fun N hN => by
    have e1 := congrArg (sq_2 N) h_aeval_eq_13
    have e2 := congruent_mod_iff_zmod_eq.1 (hB N hN)
    simp only [map_mul, int_matrix_to_zmod_smul, hP, hQ, map_add, map_sub, map_one] at e1 e2
    rw [← e2, mul_assoc, e1, mul_smul_comm]
  have map_r_eq_s : ∀ N, sq_2 N S = ((D : ℤ) : ZMod N) • 1 + sq_2 N B := fun N => by rw [hS, map_add, int_matrix_to_zmod_smul, map_one]
  have hΔ : S.det ≠ 0 := fun h0 => by
    obtain ⟨w, -, hw⟩ := h.inv_2 D₁'
    have : (2 * c * D) ^ Fintype.card ι = 0 := int_div_all_naturals_is_zero fun N hN => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have e1 : sq_2 N S * (sq_2 N (u N) * ((c : ZMod N) • 1 - sq_2 N t)) = ((2 * c * D : ℤ) : ZMod N) • sq_2 N (u N) := by
        rw [map_r_eq_s, add_mul, ← mul_assoc (sq_2 N B), ← hE N hN]
        simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add, mul_sub]
        push_cast; module
      have e2 := congrArg (fun X => (X * sq_2 N (w N)).det) e1
      have phi_preserves_sum_condition : (sq_2 N S).det = 0 := by rw [sq_2, ← RingHom.map_det, h0, map_zero]
      simp only [smul_mul_assoc, (hw N hN).2, det_mul, phi_preserves_sum_condition, zero_mul, det_smul, det_one, mul_one] at e2
      rw [Int.cast_pow, ← e2]
    have h2 := pow_eq_zero_iff (M₀ := ℤ) (n := Fintype.card ι + 1) (a := 2 * c * D) (by omega)
    rw [pow_succ, this, zero_mul] at h2
    exact mul_ne_zero (mul_ne_zero two_ne_zero hc) (by exact_mod_cast hD.ne') (h2.1 rfl)
  refine ⟨S.det, S.adjugate * (c • (B - (D : ℤ) • 1)), hΔ, fun N hN => congruent_mod_iff_zmod_eq.2 ?_, (nonsingular_matrix_complexification_is_unit hΔ).mul_left_cancel ?_⟩
  · have e1 : sq_2 N S * (sq_2 N (u N) * sq_2 N t) = sq_2 N (c • (B - (D : ℤ) • 1)) * sq_2 N (u N) := by
      have := hE N hN
      simp only [map_r_eq_s, int_matrix_to_zmod_smul, map_sub, map_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add, mul_sub,
        add_mul, sub_mul, mul_assoc] at this ⊢
      linear_combination (norm := module) this
    rw [map_mul, map_mul, map_mul, mul_assoc, ← e1, ← mul_assoc, ← map_mul _ S.adjugate, adjugate_mul, int_matrix_to_zmod_smul,
      int_matrix_to_zmod_smul, map_one, smul_mul_assoc, mul_smul_comm, one_mul]
  · have cS : mem_iterated_kernel_iff S * J' = J' * mem_iterated_kernel_iff S := by simp only [hS, map_add, complexification_respects_scalar_mult, map_one, add_mul, mul_add, h_bound_cj]; simp
    rw [← mul_assoc, ← mul_assoc _ J', cS,           mul_assoc J', ← map_mul, ← mul_assoc, mul_adjugate]
    simp only [map_mul, complexification_respects_scalar_mult, map_sub, map_one,   smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_sub, sub_mul,
      h_bound_cj]
theorem spectral_data_structure_torus_fourier_theta_series.prod_2 (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u) : spectral_data_structure_torus_fourier_theta_series (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => tiling_type (y ∘ .inl) * tiling_type (y ∘ .inr)) fun N => fromBlocks (u N) 0 0 (u N) := by
  obtain ⟨κ, hκ, ratio_le_sum_cross⟩ := h.val
  refine ⟨fun N N' a b => ?_, fun N hN => ?_, κ * κ, mul_ne_zero hκ hκ, fun N N' a b y ⟨m, hm⟩ => ?_⟩
  · have := h.zmod_cast_compatibility N N' a b
    rintro (i | i) (j | j) <;> first | exact this i j | simp
  · obtain ⟨k, h1, h2⟩ := h.mul N hN
    refine ⟨k, h1, ?_⟩
    simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, transpose_zero, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, smul_zero]
    rintro (i | i) (j | j) <;> first | exact h2 i j | simp
  · have e1 : (relation_compose (fromBlocks (u N') 0 0 (u N')) *ᵥ y) ∘ .inl = relation_compose (u N') *ᵥ (y ∘ .inl) := by
      ext i; simp [mulVec, dotProduct, int_matrix_to_complex_entry]
    have e2 : (relation_compose (fromBlocks (u N') 0 0 (u N')) *ᵥ y) ∘ .inr = relation_compose (u N') *ᵥ (y ∘ .inr) := by
      ext i; simp [mulVec, dotProduct, int_matrix_to_complex_entry]
    rw [map_mul, e1, e2, ratio_le_sum_cross N N' a b (y ∘ .inl) ⟨m ∘ .inl, funext fun i => congrFun hm (.inl i)⟩,
      ratio_le_sum_cross N N' a b (y ∘ .inr) ⟨m ∘ .inr, funext fun i => congrFun hm (.inr i)⟩]
    ring
theorem existence_of_scaled_commuting_matrix (D₁ : theta_structure_torus_fourier_theta_series Ω χ J Θ) (D₁' : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u) {φ : Matrix ι ι ℤ}
    (left_kernel_of_one_minus_eps : mem_iterated_kernel_iff φ * J = J * mem_iterated_kernel_iff φ) : ∃ (Δ : ℤ) (T : Matrix ι ι ℤ), Δ ≠ 0 ∧
      (∀ N, 0 < N → analytic_group_data N (u N * (Δ • φ)) (T * u N)) ∧ mem_iterated_kernel_iff T * J' = J' * mem_iterated_kernel_iff T := by
  have hb : ∀ a b c d : Matrix ι ι ℤ, mem_iterated_kernel_iff (fromBlocks a b c d) = fromBlocks (mem_iterated_kernel_iff a) (mem_iterated_kernel_iff b) (mem_iterated_kernel_iff c) (mem_iterated_kernel_iff d) := fun a b c d => by
    ext (i | i) (j | j) <;> rfl
  have sym_implies : mem_iterated_kernel_iff Ω * mem_iterated_kernel_iff Ω = -1 := by rw [← map_mul, D₁.form.sq]; simp
  have a1 := eq_neg_of_add_eq_zero_right D₁.sp
  have a2 : J * mem_iterated_kernel_iff Ω = -(mem_iterated_kernel_iff Ω * Jᵀ) := by
    have := congrArg (fun X => mem_iterated_kernel_iff Ω * X * mem_iterated_kernel_iff Ω) a1
    simp only [← mul_assoc, sym_implies, mul_neg, neg_mul, one_mul] at this
    rw [mul_assoc _ (mem_iterated_kernel_iff Ω), sym_implies] at this
    simpa [neg_eq_iff_eq_neg] using this
  obtain ⟨Δ, T, h1, h2, h3⟩ := existence_of_scaled_skew_adjoints D₁.prod_2 D₁'.prod_2 h.prod_2 (t := fromBlocks 0 φ (Ω * φᵀ * Ω) 0) (by
      have box_power : (Ω * φᵀ * Ω)ᵀ * Ω + Ω * φ = 0 := by simp [D₁.form.perm_congr_left_right, mul_assoc, D₁.form.sq]
      have box_scalar_multiple : φᵀ * Ω + Ω * (Ω * φᵀ * Ω) = 0 := by simp [← mul_assoc, D₁.form.sq]
      simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, transpose_zero, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, box_power, box_scalar_multiple, fromBlocks_zero]) (by
      have box_power : mem_iterated_kernel_iff (Ω * φᵀ * Ω) * J = J * mem_iterated_kernel_iff (Ω * φᵀ * Ω) := by
        rw [map_mul, map_mul, int_to_real_matrix_transpose, mul_assoc, a1, ← mul_assoc J, ← mul_assoc J, a2, mul_neg, neg_mul, neg_mul,
          ← mul_assoc, mul_assoc (mem_iterated_kernel_iff Ω), mul_assoc (mem_iterated_kernel_iff Ω) Jᵀ, ← transpose_mul, ← transpose_mul, left_kernel_of_one_minus_eps]
      simp only [hb, fromBlocks_multiply, map_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, box_power, left_kernel_of_one_minus_eps])
  refine ⟨Δ, T.toBlocks₁₂, h1, fun N hN i j => ?_, ?_⟩
  · have := h2 N hN (.inl i) (.inr j)
    rw [← fromBlocks_toBlocks T] at this
    simp only [fromBlocks_smul, fromBlocks_multiply, smul_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add] at this
    exact this
  · rw [← fromBlocks_toBlocks T, hb] at h3
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_inj] at h3
    exact h3.2.1
theorem spectral_data_structure_torus_fourier_theta_series.trans {σ' : ℂ ≃+* ℂ} (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u) (h' : spectral_data_structure_torus_fourier_theta_series Ω σ' tiling_type w_theta u') :
    spectral_data_structure_torus_fourier_theta_series Ω (σ.trans σ') Θ w_theta fun N => u' N * u N := by
  obtain ⟨κ, hκ, ratio_le_sum_cross⟩ := h.val
  obtain ⟨κ', hκ', hv'⟩ := h'.val
  refine ⟨fun N N' a b => congruent_mod_iff_zmod_eq.2 ?_, fun N hN => ?_, σ' κ * κ', by simp [hκ, hκ'], fun N N' a b y hy => ?_⟩
  · simp only [map_mul, congruent_mod_iff_zmod_eq.1 (h.zmod_cast_compatibility N N' a b), congruent_mod_iff_zmod_eq.1 (h'.zmod_cast_compatibility N N' a b)]
  · obtain ⟨k, a, b⟩ := h.mul N hN
    obtain ⟨k', a', b'⟩ := h'.mul N hN
    refine ⟨k * k', ?_, ?_⟩
    · rw [RingEquiv.trans_apply, a, ← mul_one_div, ring_aut_integer_multiple_exponent a', Int.cast_mul, mul_div_assoc]
    · simp only [congruent_mod_iff_zmod_eq, map_mul, int_matrix_to_zmod_transpose, int_matrix_to_zmod_smul, transpose_mul] at b b' ⊢
      rw [mul_assoc, mul_assoc, ← mul_assoc (sq_2 N Ω), ← mul_assoc (sq_2 N (u' N))ᵀ, ← mul_assoc (sq_2 N (u' N))ᵀ, b',
        smul_mul_assoc, mul_smul_comm, ← mul_assoc, b, smul_smul, Int.cast_mul, mul_comm]
  · rw [RingEquiv.trans_apply, ratio_le_sum_cross N N' a b y hy, map_mul, hv' N N' a b _ (scalar_matrix_commute_lattice _ hy), map_mul, mulVec_mulVec,
      mul_assoc]
theorem proportional_forms_via_isometry (D₁ : theta_structure_torus_fourier_theta_series Ω χ J Θ) (D₁' : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω)
    (hχ : ∀ m, χ' (γ *ᵥ m) = χ m) (left_kernel_of_one_minus_eps : mem_iterated_kernel_iff γ * J = J' * mem_iterated_kernel_iff γ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, Θ y = κ * tiling_type (relation_compose γ *ᵥ y) := by
  have ha : (relation_compose γ)ᵀ * relation_compose Ω * relation_compose γ = relation_compose Ω := by rw [← int_to_complex_matrix_transpose, ← map_mul, ← map_mul, hγ]
  obtain ⟨c, hc⟩ := D₁.uniq _ (pullback_preserves_function_class_torus_fourier_theta_series ha (by rw [← real_to_complex_after_int_to_real_eq_int_to_complex, ← map_mul, ← map_mul, left_kernel_of_one_minus_eps]) D₁'.c_prime_is_valid) fun m =>
    funext fun y => by rw [operator_composition_under_linear_map ha, int_matrix_vec_mul_compat_complex, D₁'.law, hχ]; rfl
  have h0 : c ≠ 0 := fun h => D₁'.ne (funext fun y => by
    simpa [h, (symplectic_inverse_bound D₁.form ha).2, -mul_neg] using congrFun hc ((-(relation_compose Ω * (relation_compose γ)ᵀ * relation_compose Ω)) *ᵥ y))
  refine ⟨c⁻¹, inv_ne_zero h0, fun y => ?_⟩
  rw [show tiling_type (relation_compose γ *ᵥ y) = c * Θ y from congrFun hc y, inv_mul_cancel_left₀ h0]
theorem character_equality_from_proportionality (D₁ : theta_structure_torus_fourier_theta_series Ω χ J Θ) (D₁' : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) {κ : ℂ}
    (h : ∀ y, has_rational_scaling y → Θ y = κ * tiling_type (relation_compose γ *ᵥ y)) (m : ι → ℤ) : χ' (γ *ᵥ m) = χ m := by
  have ha : (relation_compose γ)ᵀ * relation_compose Ω * relation_compose γ = relation_compose Ω := by rw [← int_to_complex_matrix_transpose, ← map_mul, ← map_mul, hγ]
  have h' := D₁.c_prime_is_valid.1.poly_eq_on_dense ((poly_const_torus_fourier_theta_series κ).mul (by simpa using D₁'.c_prime_is_valid.1.comp (relation_compose γ).mulVecLin 0)) h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 D₁.ne
  have := h' (y + mv_poly_zero_coeff m)
  rw [mulVec_add, int_matrix_vec_mul_compat_complex, D₁.theta_shift_integer_lattice_theta_function_lattice_shifts, D₁'.theta_shift_integer_lattice_theta_function_lattice_shifts, ← int_matrix_vec_mul_compat_complex, sesquilinear_form_matrix_transform, ha, mul_left_comm, ← h'] at this
  exact (mul_right_cancel₀ (exp_complex_nonzero _) (mul_right_cancel₀ hy this)).symm
theorem isometry_witnesses_relation {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) (h : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, Θ y = κ * tiling_type (relation_compose γ *ᵥ y)) :
    spectral_data_structure_torus_fourier_theta_series Ω (RingEquiv.refl ℂ) Θ tiling_type fun _ => γ := by
  obtain ⟨κ, hκ, h⟩ := h
  exact ⟨fun _ _ _ _ => congruent_mod_iff_zmod_eq.2 rfl, fun N _ => ⟨1, by simp, congruent_mod_iff_zmod_eq.2 (by rw [hγ, one_smul])⟩, κ, hκ,
    fun _ _ _ _ y _ => h y⟩

end matrix_quadratic_form_bounds.torus_fourier_theta_series
