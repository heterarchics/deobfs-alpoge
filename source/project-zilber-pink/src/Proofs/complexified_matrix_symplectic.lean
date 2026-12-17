import Proofs.matrix_congruence_mod_reduction
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

theorem scaled_matrix_preserves_complex_bilinear_form {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) :
    ((D : ℂ)⁻¹ • map_ofReal_formula A)ᵀ * map_ofReal_formula Ω * ((D : ℂ)⁻¹ • map_ofReal_formula A) = map_ofReal_formula Ω := by
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← int_to_complex_matrix_transpose, ← map_mul, ← map_mul, hA, numerator_map_smul,
    smul_smul, smul_smul]
  convert one_smul ℂ (map_ofReal_formula Ω); push_cast; field_simp
theorem symplectic_inverse_bound (h : complex_structure_matrix Ω) {a : Matrix ι ι ℂ} (ha : aᵀ * map_ofReal_formula Ω * a = map_ofReal_formula Ω) :
    (-(map_ofReal_formula Ω * aᵀ * map_ofReal_formula Ω)) * a = 1 ∧ a * (-(map_ofReal_formula Ω * aᵀ * map_ofReal_formula Ω)) = 1 := by
  have : (-(map_ofReal_formula Ω * aᵀ * map_ofReal_formula Ω)) * a = 1 := by
    rw [neg_mul, mul_assoc (map_ofReal_formula Ω), mul_assoc (map_ofReal_formula Ω), ha, ← map_mul, h.sq]; simp
  exact ⟨this, mul_eq_one_comm.1 this⟩
theorem mapMatrix_injective {A B : Matrix ι ι ℤ} (h : map_ofReal_formula A = map_ofReal_formula B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℂ) = B i j)

theorem mem_open_map_mul {χ₁ χ₂ chi_fn chi_two : (ι → ℤ) → ℂ} {J₁ J₂ J₁' j_matrix : Matrix ι ι ℝ} {hp_decomp h_witness_97 f_aux h_functional : (ι → ℂ) → ℂ}
    {u₁ sum_problem_instance_parameters : ℕ → Matrix ι ι ℤ} (D₁ : theta_structure_torus_fourier_theta_series Ω χ₁ J₁ hp_decomp) (D₂ : theta_structure_torus_fourier_theta_series Ω χ₂ J₂ h_witness_97) (D₁' : theta_structure_torus_fourier_theta_series Ω chi_fn J₁' f_aux)
    (D₂' : theta_structure_torus_fourier_theta_series Ω chi_two j_matrix h_functional) (h₁ : spectral_data_structure_torus_fourier_theta_series Ω σ hp_decomp f_aux u₁) (h₂ : spectral_data_structure_torus_fourier_theta_series Ω σ h_witness_97 h_functional sum_problem_instance_parameters)
    {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (left_kernel_of_one_minus_eps : over_morphism_component_properties A * J₁ = J₂ * over_morphism_component_properties A) :
    ∃ B : Matrix ι ι ℤ, Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω ∧ (∀ N, 0 < N → congruent_mod_n N (sum_problem_instance_parameters N * A) (B * u₁ N)) ∧
      over_morphism_component_properties B * J₁' = j_matrix * over_morphism_component_properties B := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := scaled_matrix_preserves_complex_bilinear_form hD hA
  set a := (D : ℂ)⁻¹ • map_ofReal_formula A with block_sign_matrix
  set A' := -(Ω * Aᵀ * Ω) with hA'
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := symplectic_inverse_bound hF ha
  have h_matrix_identity_4 : -(map_ofReal_formula Ω * aᵀ * map_ofReal_formula Ω) = (D : ℂ)⁻¹ • map_ofReal_formula A' := by
    simp [block_sign_matrix, hA', int_to_complex_matrix_transpose]
  rw [h_matrix_identity_4] at i_two_ge_one inv_gamma_mul_eq_one
  have exp_cancel : A * A' = ((D : ℤ) ^ 2) • 1 := mapMatrix_injective (by
    rw [map_mul, numerator_map_smul, map_one, ← inv_gamma_mul_eq_one, block_sign_matrix, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    convert (one_smul ℂ _).symm; push_cast; field_simp)
  set a' := (D : ℂ)⁻¹ • map_ofReal_formula A' with h_a_def
  have ha' : a'ᵀ * map_ofReal_formula Ω * a' = map_ofReal_formula Ω := by
    calc a'ᵀ * map_ofReal_formula Ω * a' = (a * a')ᵀ * map_ofReal_formula Ω * (a * a') := by
          conv_lhs => rw [← ha]
          rw [transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [inv_gamma_mul_eq_one]; simp
  have a_sq_le_j : a * real_cast_bound_at_level J₁ = real_cast_bound_at_level J₂ * a := by
    rw [block_sign_matrix, smul_mul_assoc, mul_smul_comm, ← ofReal_conj_compatibility, ← map_mul, ← map_mul, left_kernel_of_one_minus_eps]
  have h_frobenius_comm : a' * real_cast_bound_at_level J₂ = real_cast_bound_at_level J₁ * a' := by
    rw [← mul_one (a' * _), ← inv_gamma_mul_eq_one, ← mul_assoc, mul_assoc a', ← a_sq_le_j, ← mul_assoc, i_two_ge_one, one_mul]
  have hp := D₂.proj (pullback_preserves_function_class_torus_fourier_theta_series ha' h_frobenius_comm D₁.jet_implies) (fun h => D₁.ne (funext fun y => by
      simpa [i_two_ge_one] using congrFun h (a *ᵥ y))) hD (fun m => funext fun y => by
    have : a' *ᵥ cast_vec_int_to_rat (((2 * D : ℕ) : ℤ) • m) = cast_vec_int_to_rat (A' *ᵥ m + A' *ᵥ m) := by
      rw [int_vec_to_complex_smul, h_a_def, mulVec_smul, smul_mulVec, smul_smul, int_matrix_vec_mul_compat_complex, map_add, ← two_smul ℂ]
      congr 1; push_cast; field_simp
    rw [operator_composition_under_linear_map ha', this, D₁.law, D₁.chi_double_is_one, one_smul])
  obtain ⟨G, hG, N₀, hN₀, hrel⟩ := rel_eq_N_construction (Ω := Ω) (J' := J₁') (σ := σ) (u := u₁) (fun y => a *ᵥ y) (by
    rintro f ⟨x, hx, rfl⟩
    have hq : has_rational_scaling (a' *ᵥ x) := by rw [h_a_def, smul_mulVec]; exact (hx.mul _).bounded_div_instance hD
    convert h₁.l_function_satisfies_modular_property D₁' hq using 2
    rw [operator_composition_under_linear_map ha', mulVec_mulVec, i_two_ge_one, one_mulVec]) hp
  obtain ⟨w₁, m₁, hw₁⟩ := h₁.action_preserves_membership D₁'
  obtain ⟨w₂, m₂, hw₂⟩ := h₂.action_preserves_membership D₂'
  obtain ⟨κ, hκ, boolean_component_weight⟩ := h₂.val
  let b : ℕ → Matrix ι ι ℤ := fun N => sum_problem_instance_parameters N * A * w₁ N
  have galois_equivariant_pair_implies_approx_sequence : ∀ N N', 0 < N' → N ∣ N' → congruent_mod_n N (b N) (b N') := fun N N' h h' => zmod_matrix_equiv_iff.2 (by
    simp only [b, map_mul, zmod_matrix_equiv_iff.1 (h₂.galois_equivariant_pair_implies_approx_sequence N N' h h'), zmod_matrix_equiv_iff.1 (m₁.galois_equivariant_pair_implies_approx_sequence N N' h h')])
  have star : ∀ N N' : ℕ, N₀ ∣ N → 0 < N' → 2 * N ^ 2 ∣ N' → ∀ t, (N : ℂ) • t ∈ three_way_index_sum_type ι →
      κ * h_functional (map_ofReal_formula (b N') *ᵥ t) = G ((D : ℂ) • t) := fun N N' c1 c2 abs_le_one_cases t ht => by
    have h_diff_det : (N : ℂ) • (D : ℂ) • t ∈ three_way_index_sum_type ι := by rw [smul_comm]; exact nat_scalar_preserves_lattice D ht
    have e1 := (hrel N N' c1 c2 abs_le_one_cases _ (scalar_matrix_commute_lattice (w₁ N') h_diff_det)).1
    obtain ⟨v, hv', e⟩ := (zmod_matrix_equiv_iff.2 (by simpa using (hw₁ N' c2).2) : congruent_mod_n N' (u₁ N' * w₁ N') 1).congruent_mod_implies_quadratic_form_approx_2N abs_le_one_cases h_diff_det
    rw [mulVec_mulVec _ (map_ofReal_formula (u₁ N')), ← map_mul, e, map_one, one_mulVec, (hrel N N' c1 c2 abs_le_one_cases _ h_diff_det).2 v hv'] at e1
    have e2 := boolean_component_weight N N' c2 abs_le_one_cases _ (scalar_matrix_commute_lattice A (scalar_matrix_commute_lattice (w₁ N') ht))
    beta_reduce at e1
    rw [← e1, block_sign_matrix, smul_mulVec, mulVec_smul, mulVec_smul, inv_smul_smul₀ h0, e2]
    simp only [b, map_mul, mulVec_mulVec, mul_assoc]
  have h_continuous_on_3 := hG.1.1
  obtain ⟨B, hB⟩ := D₂'.matrix_content galois_equivariant_pair_implies_approx_sequence (G := fun t => ‖G ((D : ℂ) • t)‖ / ‖κ‖) (by fun_prop)
    (by
      rintro t t' ⟨N, hN, ht⟩ ht' ⟨N₁, hN₁, hg⟩
      have c : 0 < 2 * (N * N₀) ^ 2 * N₁ := by positivity
      rw [← star (N * N₀) _ (Dvd.intro_left _ rfl) c (Dvd.intro _ rfl) t (divisor_scalar_preserves_lattice (Dvd.intro _ rfl) ht), norm_mul,
        ← D₂'.theta_norm_invariant (has_rational_scaling.mul ⟨N, hN, ht⟩ _).threshold_count (hg _ c (Dvd.intro_left _ rfl)), add_sub_cancel,
        mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hκ)])
    (by
      intro t' ht'
      obtain ⟨n, hn, hz⟩ := (ht'.bounded_div_instance hD).bounded_div_instance hD
      refine ⟨_, has_rational_scaling.mul ⟨n, hn, hz⟩ (u₁ n * A' * w₂ n), n, hn, fun N hN hd => ?_⟩
      have : congruent_mod_n n (((D : ℤ) ^ 2) • 1) (b N * (u₁ n * A' * w₂ n)) := zmod_matrix_equiv_iff.2 (by
        rw [map_mul, ← zmod_matrix_equiv_iff.1 (galois_equivariant_pair_implies_approx_sequence n N hN hd)]
        simp only [b, map_mul, mul_assoc]
        rw [← mul_assoc (t_pow_r_eq n (w₁ n)), (hw₁ n hn).1, one_mul, ← mul_assoc (t_pow_r_eq n A), ← map_mul _ A, exp_cancel, int_matrix_to_zmod_smul,
          map_one, smul_mul_assoc, mul_smul_comm, one_mul, (hw₂ n hn).2])
      obtain ⟨v, boolean_component_weight, e⟩ := this.fin_enum_to_poly_ring (e := 1) (N := n) (by simp) hz
      rw [numerator_map_smul, map_one, smul_mulVec, one_mulVec, smul_smul, smul_smul] at e
      rw [mulVec_mulVec, ← map_mul]
      convert boolean_component_weight using 1
      have h1 : ((((D : ℤ) ^ 2 : ℤ) : ℂ) * (D : ℂ)⁻¹ * (D : ℂ)⁻¹) = 1 := by push_cast; field_simp
      rw [h1, one_smul, Nat.cast_one, one_smul] at e
      rw [sub_eq_iff_eq_add']; exact e)
  have link : ∀ N, 0 < N → congruent_mod_n N (sum_problem_instance_parameters N * A) (B * u₁ N) := fun N hN => zmod_matrix_equiv_iff.2 (by
    rw [map_mul _ B, zmod_matrix_equiv_iff.1 (hB N hN)]
    simp only [b, map_mul, mul_assoc, (hw₁ N hN).1, mul_one])
  have hBs : Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω := congruent_mod_all_implies_eq fun N hN => zmod_matrix_equiv_iff.2 (by
    obtain ⟨k₁, e₁, c₁⟩ := h₁.mul N hN
    obtain ⟨k₂, e₂, c₂⟩ := h₂.mul N hN
    have hk := exp_rational_eq_implies_zmod_eq hN (e₁.symm.trans e₂)
    rw [zmod_matrix_equiv_iff, map_mul, map_mul, int_matrix_to_zmod_transpose, int_matrix_to_zmod_smul] at c₁ c₂
    have c₃ := congrArg (t_pow_r_eq N) hA
    rw [map_mul, map_mul, int_matrix_to_zmod_transpose, int_matrix_to_zmod_smul] at c₃ ⊢
    rw [zmod_matrix_equiv_iff.1 (hB N hN)]
    simp only [b, map_mul]
    have c₄ := (hw₁ N hN).2
    generalize t_pow_r_eq N (u₁ N) = U at *
    generalize t_pow_r_eq N (sum_problem_instance_parameters N) = V at *
    generalize t_pow_r_eq N (w₁ N) = W at *
    generalize t_pow_r_eq N A = X at *
    generalize t_pow_r_eq N Ω = O at *
    calc (V * X * W)ᵀ * O * (V * X * W) = Wᵀ * (Xᵀ * (Vᵀ * O * V) * X) * W := by
          simp only [transpose_mul, mul_assoc]
      _ = Wᵀ * ((((D : ℤ) ^ 2 : ℤ) : ZMod N) • (Uᵀ * O * U)) * W := by
          rw [c₂, c₁, mul_smul_comm, smul_mul_assoc, c₃, hk, smul_comm]
      _ = (((D : ℤ) ^ 2 : ℤ) : ZMod N) • ((U * W)ᵀ * O * (U * W)) := by
          simp only [transpose_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]
      _ = _ := by rw [c₄]; simp)
  refine ⟨B, hBs, link, ?_⟩
  have hβ := scaled_matrix_preserves_complex_bilinear_form hD hBs
  set β := (D : ℂ)⁻¹ • map_ofReal_formula B with h_le_min
  have cubic_diophantine_bound_for_helper_fn : ∀ y, κ * h_functional (β *ᵥ y) = G y := by
    refine holomorphic_function.poly_eq_on_dense ((poly_const_torus_fourier_theta_series κ).mul (by simpa using D₂'.jet_implies.1.comp β.mulVecLin 0)) hG.1 fun y hy => ?_
    obtain ⟨N, hN, ht⟩ := hy.bounded_div_instance hD
    have ht' := divisor_scalar_preserves_lattice (Dvd.intro N₀ rfl) ht
    have c : 0 < 2 * (N * N₀) ^ 2 := by positivity
    obtain ⟨v, boolean_component_weight, e⟩ := (hB _ c).congruent_mod_implies_quadratic_form_approx_2N dvd_rfl ht'
    rw [h_le_min, smul_mulVec, ← mulVec_smul, e, D₂'.affine_transform (scalar_matrix_commute_lattice _ ht') boolean_component_weight,
      star _ _ (Dvd.intro_left _ rfl) c dvd_rfl _ ht', smul_inv_smul₀ h0]
  have h_trace_zero : ∀ p q, alternating_bilinear_form_siegel_parabolic_covering Ω (map_ofReal_formula B *ᵥ (real_cast_bound_at_level J₁' *ᵥ p + I • p)) (real_cast_bound_at_level j_matrix *ᵥ q + I • q) = 0 := fun p q => by
    refine iterate_R_ge_two hF D₂'.ne (fun c y => ?_) (D₂'.jet_implies.2 _ (J_action_eigenvalue_I D₂'.sq q))
    set v := (c * D) • (real_cast_bound_at_level J₁' *ᵥ p + I • p) with h_val_lt_one_6
    have e1 : c • map_ofReal_formula B *ᵥ (real_cast_bound_at_level J₁' *ᵥ p + I • p) = β *ᵥ v := by
      rw [h_le_min, h_val_lt_one_6, smul_mulVec, mulVec_smul, smul_smul]; congr 1; field_simp
    obtain ⟨z, rfl⟩ : ∃ z, y = β *ᵥ z := ⟨-(map_ofReal_formula Ω * βᵀ * map_ofReal_formula Ω) *ᵥ y, by rw [mulVec_mulVec, (symplectic_inverse_bound hF hβ).2, one_mulVec]⟩
    have e2 := hG.2 v (by rw [h_val_lt_one_6, mulVec_smul, J_action_eigenvalue_I D₁'.sq, smul_comm]) z
    rw [← cubic_diophantine_bound_for_helper_fn, ← cubic_diophantine_bound_for_helper_fn, mulVec_add, mul_left_comm] at e2
    rw [e1, mul_left_cancel₀ hκ e2, sesquilinear_form_matrix_transform, hβ]; rfl
  have sym_implies : over_morphism_component_properties Ω * over_morphism_component_properties Ω = -1 := by rw [← map_mul, hF.sq]; simp
  have h3 : (over_morphism_component_properties B * J₁')ᵀ * over_morphism_component_properties Ω + (over_morphism_component_properties B)ᵀ * (over_morphism_component_properties Ω * j_matrix) = 0 := by
    ext i j
    have := congrArg im (h_trace_zero (construct_H_from_e (Pi.single i 1)) (construct_H_from_e (Pi.single j 1)))
    rw [← ofReal_conj_compatibility B, mulVec_add, mulVec_smul] at this
    simp only [real_matrix_vec_mul_compat_complex, sesquilinear_form_add_left_torus_fourier_theta_series, sesquilinear_form_add_right_torus_fourier_theta_series, sesquilinear_form_smul_left_torus_fourier_theta_series, sesquilinear_form_smul_right, alternating_bilinear_form_siegel_parabolic_covering, ← ofReal_conj_compatibility Ω, mulVec_add, mulVec_smul] at this
    simpa [dotProduct, construct_H_from_e, mul_apply, mulVec, Pi.single_apply, Finset.sum_add_distrib, add_comm, mul_comm] using this
  rw [eq_neg_of_add_eq_zero_right D₂'.sp, mul_neg, ← mul_assoc, ← transpose_mul, ← sub_eq_add_neg, ← sub_mul] at h3
  have h4 := congrArg (· * over_morphism_component_properties Ω) h3
  simp only [mul_assoc, sym_implies, mul_neg, mul_one, zero_mul, neg_eq_zero, sub_eq_zero] at h4
  exact transpose_injective h4

variable {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ tiling_type w_theta : (ι → ℂ) → ℂ} {u u' : ℕ → Matrix ι ι ℤ}
theorem complexification_respects_scalar_mult (n : ℤ) (X : Matrix ι ι ℤ) : over_morphism_component_properties (n • X) = (n : ℝ) • over_morphism_component_properties X := by
  ext i j; rw [int_matrix_to_real_entry, Matrix.smul_apply, Matrix.smul_apply, int_matrix_to_real_entry]; simp
theorem nonsingular_matrix_complexification_is_unit {S : Matrix ι ι ℤ} (h : S.det ≠ 0) : IsUnit (over_morphism_component_properties S) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, over_morphism_component_properties, ← RingHom.map_det]; simpa using h
theorem existence_of_scaled_skew_adjoints (D₁ : theta_structure_torus_fourier_theta_series Ω χ J Θ) (D₁' : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u) {t : Matrix ι ι ℤ}
    (ht : tᵀ * Ω + Ω * t = 0) (left_kernel_of_one_minus_eps : over_morphism_component_properties t * J = J * over_morphism_component_properties t) : ∃ (Δ : ℤ) (T : Matrix ι ι ℤ), Δ ≠ 0 ∧
      (∀ N, 0 < N → congruent_mod_n N (u N * (Δ • t)) (T * u N)) ∧ over_morphism_component_properties T * J' = J' * over_morphism_component_properties T := by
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
  have h_aeval_eq_11 : A * Q = (D : ℤ) • P := by
    rw [hA, smul_mul_assoc, mul_assoc, adjugate_mul, mul_smul_comm, mul_one, smul_smul, hD']
  have hPQ : Pᵀ * Ω * P = Qᵀ * Ω * Q := by
    simp only [hP, hQ, transpose_add, transpose_sub, transpose_smul, transpose_one, add_mul, mul_add, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, eq_neg_of_add_eq_zero_left ht]
    module
  have countable_polynomial : over_morphism_component_properties P * J = J * over_morphism_component_properties P := by simp only [hP, map_add, complexification_respects_scalar_mult, map_one, add_mul, mul_add, left_kernel_of_one_minus_eps]; simp
  have box_theta_transform : over_morphism_component_properties Q * J = J * over_morphism_component_properties Q := by simp only [hQ, map_sub, complexification_respects_scalar_mult, map_one, sub_mul, mul_sub, left_kernel_of_one_minus_eps]; simp
  obtain ⟨B, -, hB, h_bound_cj⟩ := mem_open_map_mul D₁ D₁ D₁' D₁' h h (A := A) hD (by
      calc Aᵀ * Ω * A = (Q.det * Q.det) • (Q.adjugateᵀ * (Pᵀ * Ω * P) * Q.adjugate) := by
            simp only [hA, transpose_smul, transpose_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        _ = (Q.det * Q.det) • ((Q * Q.adjugate)ᵀ * Ω * (Q * Q.adjugate)) := by
            rw [hPQ]; simp only [transpose_mul, mul_assoc]
        _ = _ := by
            simp only [mul_adjugate, transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
              mul_one, hD', sq])
    ((nonsingular_matrix_complexification_is_unit hδ).mul_right_cancel (by
      rw [mul_assoc, ← box_theta_transform, ← mul_assoc, mul_assoc J, ← map_mul, h_aeval_eq_11, complexification_respects_scalar_mult, smul_mul_assoc, mul_smul_comm, countable_polynomial]))
  set S := (D : ℤ) • (1 : Matrix ι ι ℤ) + B with hS
  have hE : ∀ N, 0 < N → ((D : ℤ) : ZMod N) • (t_pow_r_eq N (u N) * ((c : ZMod N) • 1 + t_pow_r_eq N t)) =
      t_pow_r_eq N B * t_pow_r_eq N (u N) * ((c : ZMod N) • 1 - t_pow_r_eq N t) := fun N hN => by
    have e1 := congrArg (t_pow_r_eq N) h_aeval_eq_11
    have e2 := zmod_matrix_equiv_iff.1 (hB N hN)
    simp only [map_mul, int_matrix_to_zmod_smul, hP, hQ, map_add, map_sub, map_one] at e1 e2
    rw [← e2, mul_assoc, e1, mul_smul_comm]
  have map_r_eq_s : ∀ N, t_pow_r_eq N S = ((D : ℤ) : ZMod N) • 1 + t_pow_r_eq N B := fun N => by rw [hS, map_add, int_matrix_to_zmod_smul, map_one]
  have hΔ : S.det ≠ 0 := fun h0 => by
    obtain ⟨w, -, hw⟩ := h.action_preserves_membership D₁'
    have : (2 * c * D) ^ Fintype.card ι = 0 := int_div_all_naturals_is_zero fun N hN => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have e1 : t_pow_r_eq N S * (t_pow_r_eq N (u N) * ((c : ZMod N) • 1 - t_pow_r_eq N t)) = ((2 * c * D : ℤ) : ZMod N) • t_pow_r_eq N (u N) := by
        rw [map_r_eq_s, add_mul, ← mul_assoc (t_pow_r_eq N B), ← hE N hN]
        simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add, mul_sub]
        push_cast; module
      have e2 := congrArg (fun X => (X * t_pow_r_eq N (w N)).det) e1
      have g_inverse_lipschitz : (t_pow_r_eq N S).det = 0 := by rw [t_pow_r_eq, ← RingHom.map_det, h0, map_zero]
      simp only [smul_mul_assoc, (hw N hN).2, det_mul, g_inverse_lipschitz, zero_mul, det_smul, det_one, mul_one] at e2
      rw [Int.cast_pow, ← e2]
    have h2 := pow_eq_zero_iff (M₀ := ℤ) (n := Fintype.card ι + 1) (a := 2 * c * D) (by omega)
    rw [pow_succ, this, zero_mul] at h2
    exact mul_ne_zero (mul_ne_zero two_ne_zero hc) (by exact_mod_cast hD.ne') (h2.1 rfl)
  refine ⟨S.det, S.adjugate * (c • (B - (D : ℤ) • 1)), hΔ, fun N hN => zmod_matrix_equiv_iff.2 ?_, (nonsingular_matrix_complexification_is_unit hΔ).mul_left_cancel ?_⟩
  · have e1 : t_pow_r_eq N S * (t_pow_r_eq N (u N) * t_pow_r_eq N t) = t_pow_r_eq N (c • (B - (D : ℤ) • 1)) * t_pow_r_eq N (u N) := by
      have := hE N hN
      simp only [map_r_eq_s, int_matrix_to_zmod_smul, map_sub, map_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add, mul_sub,
        add_mul, sub_mul, mul_assoc] at this ⊢
      linear_combination (norm := module) this
    rw [map_mul, map_mul, map_mul, mul_assoc, ← e1, ← mul_assoc, ← map_mul _ S.adjugate, adjugate_mul, int_matrix_to_zmod_smul,
      int_matrix_to_zmod_smul, map_one, smul_mul_assoc, mul_smul_comm, one_mul]
  · have cS : over_morphism_component_properties S * J' = J' * over_morphism_component_properties S := by simp only [hS, map_add, complexification_respects_scalar_mult, map_one, add_mul, mul_add, h_bound_cj]; simp
    rw [← mul_assoc, ← mul_assoc _ J', cS,           mul_assoc J', ← map_mul, ← mul_assoc, mul_adjugate]
    simp only [map_mul, complexification_respects_scalar_mult, map_sub, map_one,   smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_sub, sub_mul,
      h_bound_cj]
theorem spectral_data_structure_torus_fourier_theta_series.height_prod_le (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u) : spectral_data_structure_torus_fourier_theta_series (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => tiling_type (y ∘ .inl) * tiling_type (y ∘ .inr)) fun N => fromBlocks (u N) 0 0 (u N) := by
  obtain ⟨κ, hκ, boolean_component_weight⟩ := h.val
  refine ⟨fun N N' a b => ?_, fun N hN => ?_, κ * κ, mul_ne_zero hκ hκ, fun N N' a b y ⟨m, hm⟩ => ?_⟩
  · have := h.galois_equivariant_pair_implies_approx_sequence N N' a b
    rintro (i | i) (j | j) <;> first | exact this i j | simp
  · obtain ⟨k, h1, h2⟩ := h.mul N hN
    refine ⟨k, h1, ?_⟩
    simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, transpose_zero, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, smul_zero]
    rintro (i | i) (j | j) <;> first | exact h2 i j | simp
  · have e1 : (map_ofReal_formula (fromBlocks (u N') 0 0 (u N')) *ᵥ y) ∘ .inl = map_ofReal_formula (u N') *ᵥ (y ∘ .inl) := by
      ext i; simp [mulVec, dotProduct, int_matrix_to_complex_entry]
    have e2 : (map_ofReal_formula (fromBlocks (u N') 0 0 (u N')) *ᵥ y) ∘ .inr = map_ofReal_formula (u N') *ᵥ (y ∘ .inr) := by
      ext i; simp [mulVec, dotProduct, int_matrix_to_complex_entry]
    rw [map_mul, e1, e2, boolean_component_weight N N' a b (y ∘ .inl) ⟨m ∘ .inl, funext fun i => congrFun hm (.inl i)⟩,
      boolean_component_weight N N' a b (y ∘ .inr) ⟨m ∘ .inr, funext fun i => congrFun hm (.inr i)⟩]
    ring
theorem existence_of_scaled_commuting_matrix (D₁ : theta_structure_torus_fourier_theta_series Ω χ J Θ) (D₁' : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u) {φ : Matrix ι ι ℤ}
    (left_kernel_of_one_minus_eps : over_morphism_component_properties φ * J = J * over_morphism_component_properties φ) : ∃ (Δ : ℤ) (T : Matrix ι ι ℤ), Δ ≠ 0 ∧
      (∀ N, 0 < N → congruent_mod_n N (u N * (Δ • φ)) (T * u N)) ∧ over_morphism_component_properties T * J' = J' * over_morphism_component_properties T := by
  have hb : ∀ a b c d : Matrix ι ι ℤ, over_morphism_component_properties (fromBlocks a b c d) = fromBlocks (over_morphism_component_properties a) (over_morphism_component_properties b) (over_morphism_component_properties c) (over_morphism_component_properties d) := fun a b c d => by
    ext (i | i) (j | j) <;> rfl
  have sym_implies : over_morphism_component_properties Ω * over_morphism_component_properties Ω = -1 := by rw [← map_mul, D₁.form.sq]; simp
  have a1 := eq_neg_of_add_eq_zero_right D₁.sp
  have a2 : J * over_morphism_component_properties Ω = -(over_morphism_component_properties Ω * Jᵀ) := by
    have := congrArg (fun X => over_morphism_component_properties Ω * X * over_morphism_component_properties Ω) a1
    simp only [← mul_assoc, sym_implies, mul_neg, neg_mul, one_mul] at this
    rw [mul_assoc _ (over_morphism_component_properties Ω), sym_implies] at this
    simpa [neg_eq_iff_eq_neg] using this
  obtain ⟨Δ, T, h1, h2, h3⟩ := existence_of_scaled_skew_adjoints D₁.height_prod_le D₁'.height_prod_le h.height_prod_le (t := fromBlocks 0 φ (Ω * φᵀ * Ω) 0) (by
      have bound_iterated : (Ω * φᵀ * Ω)ᵀ * Ω + Ω * φ = 0 := by simp [D₁.form.ad_L_anticommutes_with, mul_assoc, D₁.form.sq]
      have k_leq_R_bound : φᵀ * Ω + Ω * (Ω * φᵀ * Ω) = 0 := by simp [← mul_assoc, D₁.form.sq]
      simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, transpose_zero, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, bound_iterated, k_leq_R_bound, fromBlocks_zero]) (by
      have bound_iterated : over_morphism_component_properties (Ω * φᵀ * Ω) * J = J * over_morphism_component_properties (Ω * φᵀ * Ω) := by
        rw [map_mul, map_mul, int_to_real_matrix_transpose, mul_assoc, a1, ← mul_assoc J, ← mul_assoc J, a2, mul_neg, neg_mul, neg_mul,
          ← mul_assoc, mul_assoc (over_morphism_component_properties Ω), mul_assoc (over_morphism_component_properties Ω) Jᵀ, ← transpose_mul, ← transpose_mul, left_kernel_of_one_minus_eps]
      simp only [hb, fromBlocks_multiply, map_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, bound_iterated, left_kernel_of_one_minus_eps])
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
  obtain ⟨κ, hκ, boolean_component_weight⟩ := h.val
  obtain ⟨κ', hκ', hv'⟩ := h'.val
  refine ⟨fun N N' a b => zmod_matrix_equiv_iff.2 ?_, fun N hN => ?_, σ' κ * κ', by simp [hκ, hκ'], fun N N' a b y hy => ?_⟩
  · simp only [map_mul, zmod_matrix_equiv_iff.1 (h.galois_equivariant_pair_implies_approx_sequence N N' a b), zmod_matrix_equiv_iff.1 (h'.galois_equivariant_pair_implies_approx_sequence N N' a b)]
  · obtain ⟨k, a, b⟩ := h.mul N hN
    obtain ⟨k', a', b'⟩ := h'.mul N hN
    refine ⟨k * k', ?_, ?_⟩
    · rw [RingEquiv.trans_apply, a, ← mul_one_div, ring_aut_integer_multiple_exponent a', Int.cast_mul, mul_div_assoc]
    · simp only [zmod_matrix_equiv_iff, map_mul, int_matrix_to_zmod_transpose, int_matrix_to_zmod_smul, transpose_mul] at b b' ⊢
      rw [mul_assoc, mul_assoc, ← mul_assoc (t_pow_r_eq N Ω), ← mul_assoc (t_pow_r_eq N (u' N))ᵀ, ← mul_assoc (t_pow_r_eq N (u' N))ᵀ, b',
        smul_mul_assoc, mul_smul_comm, ← mul_assoc, b, smul_smul, Int.cast_mul, mul_comm]
  · rw [RingEquiv.trans_apply, boolean_component_weight N N' a b y hy, map_mul, hv' N N' a b _ (scalar_matrix_commute_lattice _ hy), map_mul, mulVec_mulVec,
      mul_assoc]
theorem proportional_forms_via_isometry (D₁ : theta_structure_torus_fourier_theta_series Ω χ J Θ) (D₁' : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω)
    (hχ : ∀ m, χ' (γ *ᵥ m) = χ m) (left_kernel_of_one_minus_eps : over_morphism_component_properties γ * J = J' * over_morphism_component_properties γ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, Θ y = κ * tiling_type (map_ofReal_formula γ *ᵥ y) := by
  have ha : (map_ofReal_formula γ)ᵀ * map_ofReal_formula Ω * map_ofReal_formula γ = map_ofReal_formula Ω := by rw [← int_to_complex_matrix_transpose, ← map_mul, ← map_mul, hγ]
  obtain ⟨c, hc⟩ := D₁.uniq _ (pullback_preserves_function_class_torus_fourier_theta_series ha (by rw [← ofReal_conj_compatibility, ← map_mul, ← map_mul, left_kernel_of_one_minus_eps]) D₁'.jet_implies) fun m =>
    funext fun y => by rw [operator_composition_under_linear_map ha, int_matrix_vec_mul_compat_complex, D₁'.law, hχ]; rfl
  have h0 : c ≠ 0 := fun h => D₁'.ne (funext fun y => by
    simpa [h, (symplectic_inverse_bound D₁.form ha).2, -mul_neg] using congrFun hc ((-(map_ofReal_formula Ω * (map_ofReal_formula γ)ᵀ * map_ofReal_formula Ω)) *ᵥ y))
  refine ⟨c⁻¹, inv_ne_zero h0, fun y => ?_⟩
  rw [show tiling_type (map_ofReal_formula γ *ᵥ y) = c * Θ y from congrFun hc y, inv_mul_cancel_left₀ h0]
theorem character_equality_from_proportionality (D₁ : theta_structure_torus_fourier_theta_series Ω χ J Θ) (D₁' : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) {κ : ℂ}
    (h : ∀ y, has_rational_scaling y → Θ y = κ * tiling_type (map_ofReal_formula γ *ᵥ y)) (m : ι → ℤ) : χ' (γ *ᵥ m) = χ m := by
  have ha : (map_ofReal_formula γ)ᵀ * map_ofReal_formula Ω * map_ofReal_formula γ = map_ofReal_formula Ω := by rw [← int_to_complex_matrix_transpose, ← map_mul, ← map_mul, hγ]
  have h' := D₁.jet_implies.1.poly_eq_on_dense ((poly_const_torus_fourier_theta_series κ).mul (by simpa using D₁'.jet_implies.1.comp (map_ofReal_formula γ).mulVecLin 0)) h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 D₁.ne
  have := h' (y + cast_vec_int_to_rat m)
  rw [mulVec_add, int_matrix_vec_mul_compat_complex, D₁.theta_shift_integer_lattice_theta_function_lattice_shifts, D₁'.theta_shift_integer_lattice_theta_function_lattice_shifts, ← int_matrix_vec_mul_compat_complex, sesquilinear_form_matrix_transform, ha, mul_left_comm, ← h'] at this
  exact (mul_right_cancel₀ (complex_exp_ne_zero_torus_fourier_theta_series _) (mul_right_cancel₀ hy this)).symm
theorem isometry_witnesses_relation {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) (h : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, Θ y = κ * tiling_type (map_ofReal_formula γ *ᵥ y)) :
    spectral_data_structure_torus_fourier_theta_series Ω (RingEquiv.refl ℂ) Θ tiling_type fun _ => γ := by
  obtain ⟨κ, hκ, h⟩ := h
  exact ⟨fun _ _ _ _ => zmod_matrix_equiv_iff.2 rfl, fun N _ => ⟨1, by simp, zmod_matrix_equiv_iff.2 (by rw [hγ, one_smul])⟩, κ, hκ,
    fun _ _ _ _ y _ => h y⟩

end matrix_quadratic_form_bounds.torus_fourier_theta_series
