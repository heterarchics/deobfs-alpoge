module
public import Proofs.modular_dot_product_exp

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex matrix_dot_product_modular

variable {g : ℕ}

private def theta_correspondence_condition (g M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  ∃ (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ζ : derivation_rank_kernel_structure g M → ℂ),
    (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
    (∀ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T →
      good_finset_gaussian_theta_transformations M (T.map σ.toEmbedding)) ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ∃ h : ℂ, h ^ 2 = (lower_block_linear_action γ τ).det ∧
        ∀ c, theta_series_zero_linear_term M (fractional_linear_transformation γ τ) c = h * ζ c * theta_series_zero_linear_term M τ (σ c)

private lemma theta_condition_from_data (hsym : theta_quasi_periodicity_and_lattice_sum) {M : ℕ} (hM : 0 < M)
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (p q : derivation_rank_kernel_structure g M → Fin g → ℤ)
    (ξ : derivation_rank_kernel_structure g M → ℂ) (hξ : ∀ c, ξ c ^ (8 * M ^ 2) = 1)
    (hinj : ∀ c c', (∀ j, (M : ℤ) ∣ p c j - p c' j) → (∀ j, (M : ℤ) ∣ q c j - q c' j) → c = c')
    (h_divisibility_cond : ∀ c, divisibility_condition_gaussian_theta_transformations M c → ∀ j, (M : ℤ) ∣ 4 * p c j ∧ (M : ℤ) ∣ 4 * q c j)
    (intermediate_claim : ∀ c c', divisibility_condition_gaussian_theta_transformations M c → divisibility_condition_gaussian_theta_transformations M c' →
      (∀ j, (2 : ℤ) ∣ 4 * p c j / M - 4 * p c' j / M) →
      (∀ j, (2 : ℤ) ∣ 4 * q c j / M - 4 * q c' j / M) → mod2_reduction M c = mod2_reduction M c')
    (hf : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∃ h : ℂ,
      h ^ 2 = (lower_block_linear_action γ τ).det ∧ ∀ c, theta_series_zero_linear_term M (fractional_linear_transformation γ τ) c =
        h * ξ c * theta_series_with_shift_gaussian_theta_transformations_2 τ (fun j => (p c j : ℝ) / M) (fun j => (q c j : ℝ) / M)) :
    theta_correspondence_condition g M γ := by
  let f : derivation_rank_kernel_structure g M → derivation_rank_kernel_structure g M :=
    fun c => (int_vec_to_fin_vec M hM (p c), int_vec_to_fin_vec M hM (q c))
  have finj : Function.Injective f := by
    intro c c' hcc
    simp only [f, Prod.mk.injEq] at hcc
    apply hinj
    · intro j
      have e := congrArg (fun v => ((v j : ℕ) : ℤ)) hcc.1
      simp only [int_vec_to_fin_vec_cast_eq_mod] at e
      exact Int.ModEq.dvd e.symm
    · intro j
      have e := congrArg (fun v => ((v j : ℕ) : ℤ)) hcc.2
      simp only [int_vec_to_fin_vec_cast_eq_mod] at e
      exact Int.ModEq.dvd e.symm
  have hq : ∀ c, divisibility_condition_gaussian_theta_transformations M c → divisibility_condition_gaussian_theta_transformations M (f c) := by
    intro c hc j
    obtain ⟨h1, h2⟩ := h_divisibility_cond c hc j
    have e1 := (four_mul_mod_parity_invariant hM h1).1
    have e2 := (four_mul_mod_parity_invariant hM h2).1
    rw [← int_vec_to_fin_vec_cast_eq_mod hM (p c) j] at e1
    rw [← int_vec_to_fin_vec_cast_eq_mod hM (q c) j] at e2
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ c c', divisibility_condition_gaussian_theta_transformations M c → divisibility_condition_gaussian_theta_transformations M c' →
      mod2_reduction M (f c) = mod2_reduction M (f c') → mod2_reduction M c = mod2_reduction M c' := by
    intro c c' hc hc' h
    obtain ⟨h1, h2⟩ := (eq_iff_componentwise_parity _ _).mp h
    apply intermediate_claim c c' hc hc'
    · intro j
      have h := h1 j
      have e1 := (four_mul_mod_parity_invariant hM (h_divisibility_cond c hc j).1).2
      have e2 := (four_mul_mod_parity_invariant hM (h_divisibility_cond c' hc' j).1).2
      simp only [f, int_vec_to_fin_vec_cast_eq_mod] at h
      generalize 4 * (p c j % (M : ℤ)) / (M : ℤ) = A at h e1
      generalize 4 * (p c' j % (M : ℤ)) / (M : ℤ) = A' at h e2
      generalize 4 * p c j / (M : ℤ) = B at e1 ⊢
      generalize 4 * p c' j / (M : ℤ) = B' at e2 ⊢
      omega
    · intro j
      have h := h2 j
      have e1 := (four_mul_mod_parity_invariant hM (h_divisibility_cond c hc j).2).2
      have e2 := (four_mul_mod_parity_invariant hM (h_divisibility_cond c' hc' j).2).2
      simp only [f, int_vec_to_fin_vec_cast_eq_mod] at h
      generalize 4 * (q c j % (M : ℤ)) / (M : ℤ) = A at h e1
      generalize 4 * (q c' j % (M : ℤ)) / (M : ℤ) = A' at h e2
      generalize 4 * q c j / (M : ℤ) = B at e1 ⊢
      generalize 4 * q c' j / (M : ℤ) = B' at e2 ⊢
      omega
  refine ⟨Equiv.ofBijective f ⟨finj, Finite.injective_iff_surjective.mp finj⟩,
    fun c => ξ c * exp (2 * Real.pi * I * (((fun j => ((p c j % M : ℤ) : ℝ) / M) ⬝ᵥ
      fun j => ((q c j / M : ℤ) : ℝ) : ℝ) : ℂ)), fun c => ?_, fun T hT => ?_, fun τ hτ => ?_⟩
  · rw [mul_pow, hξ, one_mul]
    exact exp_dot_product_power_is_one M (fun j => p c j % M) (fun j => q c j / M)
  · have e : T.map (Equiv.ofBijective f ⟨finj, Finite.injective_iff_surjective.mp finj⟩).toEmbedding
        = T.image f := by
      rw [Finset.map_eq_image]
      rfl
    rw [e]
    exact injective_preserves_property_image f finj hq nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat T hT
  · obtain ⟨h, hh, hc⟩ := hf τ hτ
    refine ⟨h, hh, fun c => ?_⟩
    rw [hc, gaussian_sum_decomposition_matrix_dot_product_modular hsym hM]
    simp only [mul_assoc]
    rfl

private lemma theta_condition_identity_matrix (M : ℕ) : theta_correspondence_condition g M 1 := by
  have hd_one_one : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j
    simp [toBlocks₁₁, one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j
    simp [toBlocks₁₂, one_apply]
  refine ⟨Equiv.refl _, fun _ => 1, fun _ => one_pow _, fun T hT => by simpa using hT,
    fun τ _ => ⟨1, ?_, fun c => ?_⟩⟩
  · simp [automorphy_factor_identity]
  · simp [fractional_linear_transformation, upper_block_linear_action, automorphy_factor_identity, hd_one_one, h12]

private lemma theta_condition_multiplicative (hact : symplectic_action_well_definedness) {M : ℕ}
    {γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ)
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h' : theta_correspondence_condition g M γ')
    (h : theta_correspondence_condition g M γ) : theta_correspondence_condition g M (γ' * γ) := by
  obtain ⟨σ', ζ', hζ', ht', hf'⟩ := h'
  obtain ⟨σ, ζ, hζ, ht, hf⟩ := h
  refine ⟨σ'.trans σ, fun c => ζ' c * ζ (σ' c), fun c => by rw [mul_pow, hζ', hζ, one_mul],
    fun T hT => ?_, fun τ hτ => ?_⟩
  · rw [Equiv.trans_toEmbedding, ← Finset.map_map]
    exact ht _ (ht' T hT)
  obtain ⟨hu, hs, hcomp⟩ := hact g γ hγ τ hτ
  obtain ⟨k, hk, orthogonality_condition⟩ := hf τ hτ
  obtain ⟨k', hk', hf'_bound⟩ := hf' _ hs
  refine ⟨k' * k, ?_, fun c => ?_⟩
  · rw [automorphy_factor_cocycle _ _ _ hu, det_mul, mul_pow, hk', hk]
  · rw [hcomp γ' hγ', hf'_bound, orthogonality_condition, Equiv.trans_apply]
    ring

private lemma theta_condition_inverse (hact : symplectic_action_well_definedness) {M : ℕ} (hM : 0 < M)
    {γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hδ : δ ∈ symplecticGroup (Fin g) ℤ) (h_sum_bound_29 : γ * δ = 1) (h : theta_correspondence_condition g M γ) :
    theta_correspondence_condition g M δ := by
  obtain ⟨σ, ζ, hζ, ht, hf⟩ := h
  have zeta_nonneg : ∀ c, ζ c ≠ 0 := by
    intro c h0
    have := hζ c
    rw [h0, zero_pow (by positivity)] at this
    exact zero_ne_one this
  refine ⟨σ.symm, fun d => (ζ (σ.symm d))⁻¹, fun d => by rw [inv_pow, hζ, inv_one],
    equiv_preserves_property_symm σ ht, fun τ hτ => ?_⟩
  obtain ⟨h_mem_weight_ge, hsδ, h_act_result⟩ := hact g δ hδ τ hτ
  obtain ⟨act_result, -, -⟩ := hact g γ hγ _ hsδ
  have h_rk_apply : fractional_linear_transformation γ (fractional_linear_transformation δ τ) = τ := by
    rw [← h_act_result γ hγ, h_sum_bound_29]
    have hd_one_one : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
      ext i j
      simp [toBlocks₁₁, one_apply]
    have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
      ext i j
      simp [toBlocks₁₂, one_apply]
    simp [fractional_linear_transformation, upper_block_linear_action, automorphy_factor_identity, hd_one_one, h12]
  obtain ⟨k, hk, orthogonality_condition⟩ := hf _ hsδ
  rw [h_rk_apply] at orthogonality_condition
  have transition_matrix_existence : k ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hk
    exact act_result.ne_zero hk.symm
  have h_bound_120 := automorphy_factor_cocycle γ δ τ h_mem_weight_ge
  rw [h_sum_bound_29, automorphy_factor_identity] at h_bound_120
  have det_bound_divisibility := congrArg Matrix.det h_bound_120
  rw [det_one, det_mul, ← hk] at det_bound_divisibility
  refine ⟨k⁻¹, ?_, fun d => ?_⟩
  · rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right det_bound_divisibility.symm
  · have e := orthogonality_condition (σ.symm d)
    rw [Equiv.apply_symm_apply] at e
    rw [e]
    field_simp [zeta_nonneg (σ.symm d), transition_matrix_existence]

private lemma identity_matrix_representable (hinv : theta_modular_transformation_gaussian_theta_transformations_2) (hsym : theta_quasi_periodicity_and_lattice_sum)
    {M : ℕ} (hM : 0 < M) : theta_correspondence_condition g M (J (Fin g) ℤ) := by
  have e1 : exp (Real.pi / 4 * I) ^ 2 = I := by
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  set κ : ℂ := exp (Real.pi / 4 * I) ^ g with hκ
  have h_nonneg_expression : κ ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have h_softplus_cont_diff : κ ^ 2 = I ^ g := by rw [hκ, ← pow_mul, mul_comm g 2, pow_mul, e1]
  have h_kappa_pow_eight : κ ^ 8 = 1 := by
    rw [show 8 = 2 * 4 from rfl, pow_mul, h_softplus_cont_diff, ← pow_mul, mul_comm g 4, pow_mul,
      Complex.I_pow_four, one_pow]
  have hden : ∀ τ, lower_block_linear_action (J (Fin g) ℤ) τ = τ := by
    intro τ
    simp [lower_block_linear_action, J]
  have hact : ∀ τ, fractional_linear_transformation (J (Fin g) ℤ) τ = -τ⁻¹ := by
    intro τ
    have hm : ((-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ)) = -1 := by
      ext i j
      by_cases h : i = j <;> simp [one_apply, h]
    rw [fractional_linear_transformation, hden]
    simp [upper_block_linear_action, J, hm]
  have hdvd : ∀ c : derivation_rank_kernel_structure g M, divisibility_condition_gaussian_theta_transformations M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  apply theta_condition_from_data hsym hM _ (fun c j => ((c.2 j : ℕ) : ℤ))
    (fun c j => -((c.1 j : ℕ) : ℤ)) (fun c => κ⁻¹ * exp (2 * Real.pi * I *
      (((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ fun j => (((c.2 j : ℕ) : ℤ) : ℝ) / M : ℝ) : ℂ)))
  · intro c
    rw [mul_pow, root_of_unity_power_bound hM, inv_pow, show 8 * M ^ 2 = 8 * M ^ 2 from rfl, pow_mul,
      h_kappa_pow_eight, one_pow, inv_one, one_mul]
  · intro c c' h1 h2
    refine Prod.ext (funext fun j => ?_) (funext fun j => fin_eq_of_int_diff_div_M (h1 j))
    have := h2 j
    rw [neg_sub_neg] at this
    exact (fin_eq_of_int_diff_div_M this).symm
  · intro c hc j
    refine ⟨(hdvd c hc j).2, ?_⟩
    rw [mul_neg]
    exact (dvd_neg).mpr (hdvd c hc j).1
  · intro c c' hc hc' h1 h2
    rw [eq_iff_componentwise_parity]
    refine ⟨fun j => ?_, h1⟩
    have := h2 j
    simp only [mul_neg] at this
    rw [Int.neg_ediv_of_dvd (hdvd c hc j).1, Int.neg_ediv_of_dvd (hdvd c' hc' j).1,
      neg_sub_neg] at this
    exact dvd_sub_comm.mp this
  · intro τ hτ
    obtain ⟨h, hh, hθ⟩ := hinv g τ hτ
    refine ⟨h * κ, ?_, fun c => ?_⟩
    · rw [hden, mul_pow, hh, h_softplus_cont_diff, det_neg, det_smul, Fintype.card_fin]
      calc (-1 : ℂ) ^ g * (I ^ g * τ.det) * I ^ g = ((-1) * I * I) ^ g * τ.det := by ring
        _ = τ.det := by
          rw [show (-1 : ℂ) * I * I = 1 by rw [mul_assoc, I_mul_I]; ring, one_pow, one_mul]
    · rw [hact, (hsym g).2.2, hθ]
      have hneg : -(fun j => ((c.1 j : ℕ) : ℝ) / M) =
          fun j => ((-((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M := by
        funext j
        simp [neg_div]
      rw [hneg, nat_int_real_cast_eq c.1, nat_int_real_cast_eq c.2, mul_assoc h κ, ← mul_assoc κ,
        mul_inv_cancel₀ h_nonneg_expression, one_mul]

private lemma block_matrix_representable (pred_trace : theta_shift_by_integer_matrix)
    (hsym : theta_quasi_periodicity_and_lattice_sum) {M : ℕ} (hM2 : 2 ∣ M) (hM : 0 < M)
    (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) :
    theta_correspondence_condition g M (fromBlocks 1 B 0 1) := by
  obtain ⟨m, hm⟩ := hM2
  have omega1_relation : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have witt_map_eq_2 : (M : ℤ) = 2 * m := by exact_mod_cast hm
  have h_abs_m_eq : (M : ℝ) = 2 * m := by exact_mod_cast hm
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hden : ∀ τ, lower_block_linear_action (fromBlocks 1 B 0 1) τ = 1 := by
    intro τ
    simp [lower_block_linear_action]
  have hact : ∀ τ, fractional_linear_transformation (fromBlocks 1 B 0 1) τ = τ + B.map Int.cast := by
    intro τ
    simp [fractional_linear_transformation, upper_block_linear_action, hden]
  have hdvd : ∀ c : derivation_rank_kernel_structure g M, divisibility_condition_gaussian_theta_transformations M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  have h_sq_eq : ∀ c : derivation_rank_kernel_structure g M, divisibility_condition_gaussian_theta_transformations M c → ∀ j,
      (M : ℤ) ∣ 4 * (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j := by
    intro c hc j
    rw [matrix_vecmul_scalar_commute]
    exact matrix_vecmul_divisibility B (fun k => (hdvd c hc k).1) j
  have h_abs_m_bound : ∀ j, (M : ℤ) ∣ 4 * (m * B j j) := fun j => ⟨2 * B j j, by rw [witt_map_eq_2]; ring⟩
  have hq4 : ∀ c : derivation_rank_kernel_structure g M, divisibility_condition_gaussian_theta_transformations M c → ∀ j,
      4 * (((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j) / M =
        4 * ((c.2 j : ℕ) : ℤ) / M + (B *ᵥ fun k => 4 * ((c.1 k : ℕ) : ℤ) / M) j + 2 * B j j := by
    intro c hc j
    rw [mul_add, mul_add, Int.add_ediv_of_dvd_right (h_abs_m_bound j),
      Int.add_ediv_of_dvd_right (h_sq_eq c hc j), matrix_vecmul_scalar_commute,
      matrix_vecmul_div_commute B omega1_relation (fun k => by exact (hdvd c hc k).1),
      show 4 * ((m : ℤ) * B j j) = M * (2 * B j j) by rw [witt_map_eq_2]; ring,
      Int.mul_ediv_cancel_left _ omega1_relation]
  apply theta_condition_from_data hsym hM _ (fun c j => ((c.1 j : ℕ) : ℤ))
    (fun c j => ((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j)
    (fun c => exp (-(Real.pi * I *
      (((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ
          fun i => ((B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) i : ℝ) / M : ℝ) +
        ((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))))
  · intro c
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    refine exp_eq_one_of_integer_multiple_of_pi_i (-(4 * ((fun j => ((c.1 j : ℕ) : ℤ)) ⬝ᵥ
      B *ᵥ fun j => ((c.1 j : ℕ) : ℤ)) + 4 * M * ((fun j => ((c.1 j : ℕ) : ℤ)) ⬝ᵥ
        fun j => B j j))) ?_
    rw [dot_product_div_both_sides, dot_product_div_one_side]
    push_cast
    field_simp
    ring
  · intro c c' h1 h2
    have e1 : c.1 = c'.1 := funext fun j => fin_eq_of_int_diff_div_M (h1 j)
    simp only [e1, add_sub_add_right_eq_sub] at h2
    exact Prod.ext e1 (funext fun j => fin_eq_of_int_diff_div_M (h2 j))
  · intro c hc j
    refine ⟨(hdvd c hc j).1, ?_⟩
    rw [mul_add, mul_add]
    exact dvd_add (dvd_add (hdvd c hc j).2 (h_sq_eq c hc j)) (h_abs_m_bound j)
  · intro c c' hc hc' h1 h2
    rw [eq_iff_componentwise_parity]
    refine ⟨h1, fun j => ?_⟩
    have h2' := h2 j
    rw [hq4 c hc j, hq4 c' hc' j] at h2'
    have etale_lifting_3 : (2 : ℤ) ∣ (B *ᵥ fun k => 4 * ((c.1 k : ℕ) : ℤ) / M) j -
        (B *ᵥ fun k => 4 * ((c'.1 k : ℕ) : ℤ) / M) j := by
      rw [← Pi.sub_apply, ← mulVec_sub]
      exact matrix_vecmul_divisibility B (fun k => h1 k) j
    have := dvd_sub h2' etale_lifting_3
    convert this using 1
    ring
  · intro τ hτ
    refine ⟨1, by rw [hden, det_one, one_pow], fun c => ?_⟩
    rw [hact, (hsym g).2.2, pred_trace g τ hτ B hB, nat_int_real_cast_eq c.1, nat_int_real_cast_eq c.2,
      mat_vec_div_compat, one_mul]
    congr 2
    funext j
    simp only [Pi.add_apply]
    push_cast
    have hm0 : (m : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h_abs_m_eq
      exact hMr h_abs_m_eq
    rw [h_abs_m_eq]
    field_simp

private lemma unimodular_block_representable (huni : theta_modular_transform_under_integer_gaussian_theta_transformations_3)
    (hsym : theta_quasi_periodicity_and_lattice_sum) {M : ℕ} (hM : 0 < M) (U : Matrix (Fin g) (Fin g) ℤ)
    (hU : IsUnit U.det) : theta_correspondence_condition g M (fromBlocks U 0 0 (U⁻¹)ᵀ) := by
  have omega1_relation : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hUinv : U⁻¹ * U = 1 := nonsing_inv_mul U hU
  have mul_nonsing_inv_eq : U * U⁻¹ = 1 := mul_nonsing_inv U hU
  have poly_inequality : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv_eq, transpose_one]
  have hden : ∀ τ, lower_block_linear_action (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      ((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ) := by
    intro τ
    simp [lower_block_linear_action]
  have hV : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ))⁻¹ = (U.map Int.cast)ᵀ := by
    refine inv_eq_left_inv ?_
    rw [← transpose_map]
    refine (int_matrix_map_mul_matrix_quadratic_forms_2 (R := ℂ) _ _).symm.trans ?_
    rw [← transpose_mul, hUinv, transpose_one, Matrix.map_one] <;> simp
  have hact : ∀ τ, fractional_linear_transformation (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      U.map Int.cast * τ * (U.map Int.cast)ᵀ := by
    intro τ
    rw [fractional_linear_transformation, hden, hV]
    simp [upper_block_linear_action]
  have hR : (U.map (Int.cast : ℤ → ℝ))⁻¹ = (U⁻¹).map Int.cast := by
    refine inv_eq_left_inv ?_
    refine (int_matrix_map_mul_matrix_quadratic_forms_2 (R := ℝ) _ _).symm.trans ?_
    rw [hUinv, Matrix.map_one] <;> simp
  have det_bound_divisibility : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det = (((U⁻¹)ᵀ).det : ℂ) :=
    (RingHom.map_det (Int.castRingHom ℂ) ((U⁻¹)ᵀ)).symm
  have hu : IsUnit ((U⁻¹)ᵀ).det := by
    rw [det_transpose]
    exact isUnit_nonsing_inv_det U hU
  obtain ⟨k, transfer_prop_a, tk_plus_one_le⟩ : ∃ k : ℂ, k ^ 2 = (((U⁻¹)ᵀ).det : ℂ) ∧ k ^ 4 = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h
    · exact ⟨1, by simp [h], by simp⟩
    · exact ⟨I, by simp [h], Complex.I_pow_four⟩
  have transition_matrix_existence : k ≠ 0 := by
    rintro rfl
    norm_num at tk_plus_one_le
  have hdvd : ∀ c : derivation_rank_kernel_structure g M, divisibility_condition_gaussian_theta_transformations M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  apply theta_condition_from_data hsym hM _ (fun c => Uᵀ *ᵥ fun j => ((c.1 j : ℕ) : ℤ))
    (fun c => U⁻¹ *ᵥ fun j => ((c.2 j : ℕ) : ℤ)) (fun _ => k⁻¹)
  · intro c
    rw [inv_pow, show 8 * M ^ 2 = 4 * (2 * M ^ 2) by ring, pow_mul, tk_plus_one_le, one_pow, inv_one]
  · intro c c' h1 h2
    exact Prod.ext (funext fun j => fin_eq_of_int_diff_div_M (left_inverse_mod_cancel _ _ poly_inequality h1 j))
      (funext fun j => fin_eq_of_int_diff_div_M (left_inverse_mod_cancel _ _ mul_nonsing_inv_eq h2 j))
  · intro c hc j
    constructor
    · rw [matrix_vecmul_scalar_commute]
      exact matrix_vecmul_divisibility _ (fun k => (hdvd c hc k).1) j
    · rw [matrix_vecmul_scalar_commute]
      exact matrix_vecmul_divisibility _ (fun k => (hdvd c hc k).2) j
  · intro c c' hc hc' h1 h2
    rw [eq_iff_componentwise_parity]
    constructor
    · refine left_inverse_mod_cancel _ _ poly_inequality (fun j => ?_)
      have := h1 j
      rwa [matrix_vecmul_scalar_commute, matrix_vecmul_scalar_commute, matrix_vecmul_div_commute _ omega1_relation (fun k => (hdvd c hc k).1),
        matrix_vecmul_div_commute _ omega1_relation (fun k => (hdvd c' hc' k).1)] at this
    · refine left_inverse_mod_cancel _ _ mul_nonsing_inv_eq (fun j => ?_)
      have := h2 j
      rwa [matrix_vecmul_scalar_commute, matrix_vecmul_scalar_commute, matrix_vecmul_div_commute _ omega1_relation (fun k => (hdvd c hc k).2),
        matrix_vecmul_div_commute _ omega1_relation (fun k => (hdvd c' hc' k).2)] at this
  · intro τ hτ
    refine ⟨k, by rw [hden, det_bound_divisibility, transfer_prop_a], fun c => ?_⟩
    rw [hact, (hsym g).2.2, huni g τ hτ U hU, hR, nat_int_real_cast_eq c.1, nat_int_real_cast_eq c.2,
      ← transpose_map, mat_vec_div_compat, mat_vec_div_compat, mul_inv_cancel₀ transition_matrix_existence, one_mul]

theorem main_representability_conclusion : main_implication_b_gaussian_theta_transformations := by
  intro hinv pred_trace huni hsym hgen hact g M hM2 hM γ hγ
  suffices key : ∀ x : symplecticGroup (Fin g) ℤ, theta_correspondence_condition g M x.1 from key ⟨γ, hγ⟩
  intro x
  have hx : x ∈ Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ} := by
    rw [hgen g]
    exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with h | ⟨B, hB, h⟩ | ⟨U, hU, h⟩
    · rw [h]
      exact identity_matrix_representable hinv hsym hM
    · rw [h]
      exact block_matrix_representable pred_trace hsym hM2 hM B hB
    · rw [h]
      exact unimodular_block_representable huni hsym hM U hU
  | one => exact theta_condition_identity_matrix M
  | mul y z _ _ hy hz => exact theta_condition_multiplicative hact y.2 z.2 hy hz
  | inv y _ hy =>
    exact theta_condition_inverse hact hM y.2 (y⁻¹).2 (congrArg Subtype.val (mul_inv_cancel y)) hy

end bounded_height_framework_2.gaussian_theta_transformations
