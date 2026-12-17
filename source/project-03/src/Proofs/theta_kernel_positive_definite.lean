module
public import Proofs.theta_transformation_psd
public import Proofs.symmetric_matrix_decomposition_2

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex Filter Topology

variable {g : ℕ}

private theorem posdef_is_locally_persistent {T : Type*} [TopologicalSpace T] {t₀ : T}
    {F : T → Matrix (Fin g) (Fin g) ℝ} (hF : ContinuousAt F t₀) (hsymm : ∀ t, (F t).IsHermitian)
    (h0 : (F t₀).PosDef) : ∀ᶠ t in 𝓝 t₀, (F t).PosDef := by
  obtain ⟨-, h_dot_product_pos⟩ := posDef_iff_dotProduct_mulVec.mp h0
  have hK : IsCompact (Metric.sphere (0 : Fin g → ℝ) 1) := isCompact_sphere 0 1
  have hcont : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × (Fin g → ℝ) => p.2 ⬝ᵥ p.1 *ᵥ p.2 :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  have hloc : ∀ᶠ Z in 𝓝 (F t₀), ∀ u ∈ Metric.sphere (0 : Fin g → ℝ) 1, 0 < u ⬝ᵥ Z *ᵥ u := by
    refine hK.eventually_forall_of_forall_eventually fun u hu => ?_
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    have hpos : 0 < u ⬝ᵥ F t₀ *ᵥ u := by simpa using h_dot_product_pos hu0
    exact (hcont.tendsto (F t₀, u)).eventually (lt_mem_nhds hpos)
  filter_upwards [hF.eventually hloc] with t ht
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hsymm t, fun x hx => ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, hn.ne']
  have h1 := ht _ hu
  have heq : (‖x‖⁻¹ • x) ⬝ᵥ F t *ᵥ (‖x‖⁻¹ • x) = ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ F t *ᵥ x) := by
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [heq] at h1
  have h2 : 0 < x ⬝ᵥ F t *ᵥ x := pos_of_mul_pos_right h1 (by positivity)
  simpa using h2

private theorem symmetric_part_imag_is_hermitian (x : Matrix (Fin g) (Fin g) ℂ) :
    ((x + xᵀ).map Complex.im).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [add_comm]

private theorem unitary_of_special {τ : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imag τ) :
    τ ∈ positive_definite_imaginary_set g := by
  have hs : τᵀ = τ := h.1
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [hs, Matrix.map_add _ Complex.add_im]
  exact h.2.add h.2

private theorem opaque_set_is_open : IsOpen {x : Fin g → Fin g → ℂ | Matrix.of x ∈ positive_definite_imaginary_set g} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hc : Continuous fun y : Fin g → Fin g → ℂ =>
      ((Matrix.of y + (Matrix.of y)ᵀ).map Complex.im) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    fun_prop
  exact posdef_is_locally_persistent hc.continuousAt (fun y => symmetric_part_imag_is_hermitian _) hx

private theorem unitary_perturbation {τ X : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) (hX : X.IsSymm) :
    ∀ᶠ t : ℂ in 𝓝 0, symmetric_positive_definite_imag (τ + t • X) := by
  have hc : Continuous fun t : ℂ => (τ + t • X).map Complex.im := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hsymm : ∀ t : ℂ, ((τ + t • X).map Complex.im).IsHermitian := fun t =>
    Matrix.IsHermitian.ext fun i j => by
      simp [hτ.1.apply i j, hX.apply i j]
  have h0 : ((τ + (0 : ℂ) • X).map Complex.im).PosDef := by simpa using hτ.2
  filter_upwards [posdef_is_locally_persistent hc.continuousAt hsymm h0] with t ht
  exact ⟨hτ.1.add (hX.smul t), ht⟩


private theorem symplectic_block_identities_gaussian_theta_transformations_3 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) ∧
      (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) -
          (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) -
          (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := by
  have h := (SymplecticGroup.mem_iff').1 hγ
  rw [← fromBlocks_toBlocks γ, fromBlocks_transpose, J, fromBlocks_multiply,
    fromBlocks_multiply] at h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    Matrix.neg_mul] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.1 h
  have ceiling_quotient_formula := congrArg (Int.castRingHom ℂ).mapMatrix h1
  have degree_formula_local_embedding_approximation := congrArg (Int.castRingHom ℂ).mapMatrix h2
  have unit_shift_lemma := congrArg (Int.castRingHom ℂ).mapMatrix h3
  have pair_four_eq_neg_2 := congrArg (Int.castRingHom ℂ).mapMatrix h4
  simp only [map_add, map_neg, map_mul, map_zero, map_one, RingHom.mapMatrix_apply,
    Int.coe_castRingHom] at ceiling_quotient_formula degree_formula_local_embedding_approximation unit_shift_lemma pair_four_eq_neg_2
  refine ⟨add_neg_eq_zero.1 ceiling_quotient_formula, ?_, ?_, add_neg_eq_zero.1 pair_four_eq_neg_2⟩
  · rw [← neg_inj, neg_sub, sub_eq_add_neg]
    exact degree_formula_local_embedding_approximation
  · rw [sub_eq_add_neg]
    exact unit_shift_lemma

private theorem theta_transformation_difference {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ τ' : Matrix (Fin g) (Fin g) ℂ} (hτ' : τ'.IsSymm)
    (hQ : IsUnit (lower_block_linear_action γ τ).det) (hQ' : IsUnit (lower_block_linear_action γ τ').det)
    (hs : (fractional_linear_transformation γ τ').IsSymm) :
    fractional_linear_transformation γ τ' - fractional_linear_transformation γ τ =
      ((lower_block_linear_action γ τ')⁻¹)ᵀ * (τ' - τ) * (lower_block_linear_action γ τ)⁻¹ := by
  obtain ⟨h1, h2, h3, h4⟩ := symplectic_block_identities_gaussian_theta_transformations_3 hγ
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ)
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ)
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)
  have hq_exists : lower_block_linear_action γ τ = C * τ + D := rfl
  have h_lower_block_eq : lower_block_linear_action γ τ' = C * τ' + D := rfl
  have h_det_nonzero : upper_block_linear_action γ τ = A * τ + B := rfl
  have upper_block_eq : upper_block_linear_action γ τ' = A * τ' + B := rfl
  unfold fractional_linear_transformation at hs ⊢
  set Q := lower_block_linear_action γ τ
  set Q' := lower_block_linear_action γ τ'
  set N := upper_block_linear_action γ τ
  set N' := upper_block_linear_action γ τ'
  have hs' : N' * Q'⁻¹ = (Q'⁻¹)ᵀ * N'ᵀ := by
    have := hs
    unfold Matrix.IsSymm at this
    rw [transpose_mul] at this
    exact this.symm
  have h_transpose_mul_inv : Q'ᵀ * (Q'⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul _ hQ', transpose_one]
  have e1 : Q'ᵀ * ((Q'⁻¹)ᵀ * N'ᵀ) * Q = N'ᵀ * Q := by
    rw [← Matrix.mul_assoc Q'ᵀ, h_transpose_mul_inv, Matrix.one_mul]
  have e2 : Q'ᵀ * (N * Q⁻¹) * Q = Q'ᵀ * N := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hQ, Matrix.mul_one]
  have key : Q'ᵀ * (N' * Q'⁻¹ - N * Q⁻¹) * Q = τ' - τ := by
    rw [hs', Matrix.mul_sub, Matrix.sub_mul, e1, e2, hq_exists, h_lower_block_eq, upper_block_eq, h_det_nonzero, transpose_add,
      transpose_add, transpose_mul, transpose_mul, hτ'.eq]
    have expand : (τ' * Aᵀ + Bᵀ) * (C * τ + D) - (τ' * Cᵀ + Dᵀ) * (A * τ + B) =
        τ' * (Aᵀ * C - Cᵀ * A) * τ + τ' * (Aᵀ * D - Cᵀ * B) + (Bᵀ * C - Dᵀ * A) * τ +
          (Bᵀ * D - Dᵀ * B) := by
      noncomm_ring
    have real_inequality_convexity : Bᵀ * C - Dᵀ * A = -1 := by rw [← h3]; abel
    rw [expand, h1, sub_self, h2, real_inequality_convexity, h4, sub_self]
    simp [sub_eq_add_neg]
  have h_det_is_unit : IsUnit Q'ᵀ.det := by rwa [det_transpose]
  have back : N' * Q'⁻¹ - N * Q⁻¹ =
      (Q'ᵀ)⁻¹ * (Q'ᵀ * (N' * Q'⁻¹ - N * Q⁻¹) * Q) * Q⁻¹ := by
    rw [Matrix.mul_assoc Q'ᵀ _ Q, nonsing_inv_mul_cancel_left _ _ h_det_is_unit,
      mul_nonsing_inv_cancel_right _ _ hQ]
  rw [back, key, transpose_nonsing_inv]

private theorem theta_kernel_has_deriv_at {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm)
    (hτ : τ.IsSymm) (hQ : IsUnit (lower_block_linear_action γ τ).det)
    (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ t : ℂ in 𝓝 0, IsUnit (lower_block_linear_action γ (τ + t • X)).det ∧
      (fractional_linear_transformation γ (τ + t • X)).IsSymm) :
    HasDerivAt (fun t : ℂ => Matrix.of.symm (fractional_linear_transformation γ (τ + t • X)))
      (Matrix.of.symm (((lower_block_linear_action γ τ)⁻¹)ᵀ * X * (lower_block_linear_action γ τ)⁻¹))
      0 := by
  set Q := lower_block_linear_action γ τ
  have eventually_near_zero_2 : ∀ᶠ t : ℂ in 𝓝[≠] 0,
      slope (fun t : ℂ => Matrix.of.symm (fractional_linear_transformation γ (τ + t • X))) 0 t =
        Matrix.of.symm (((lower_block_linear_action γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds homogeneous_form_eval_diophantine_approximation_main_2, self_mem_nhdsWithin]
      with t ht height_of_finite_family_nonneg
    have hsub := theta_transformation_difference hγ (τ := τ) (τ' := τ + t • X) (hτ.add (hX.smul t)) hQ
      ht.1 ht.2
    rw [slope_def_module, sub_zero, zero_smul, add_zero]
    change t⁻¹ • (fractional_linear_transformation γ (τ + t • X) - fractional_linear_transformation γ τ) =
      ((lower_block_linear_action γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹
    rw [hsub, add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul,
      inv_smul_smul₀ (Set.mem_compl_singleton_iff.1 height_of_finite_family_nonneg)]
  rw [hasDerivAt_iff_tendsto_slope]
  refine Tendsto.congr'
    (f₁ := fun t : ℂ => Matrix.of.symm (((lower_block_linear_action γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹))
    (eventually_near_zero_2.mono fun t ht => ht.symm) ?_
  have hden : Continuous fun t : ℂ => lower_block_linear_action γ (τ + t • X) := by
    unfold lower_block_linear_action
    exact (continuous_const.matrix_mul (continuous_const.add
      (continuous_id.smul continuous_const))).add continuous_const
  have hinv : ContinuousAt Inv.inv (lower_block_linear_action γ (τ + (0 : ℂ) • X)) := by
    rw [zero_smul, add_zero]
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hQ.ne_zero
  have hc : ContinuousAt
      (fun t : ℂ => ((lower_block_linear_action γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹) 0 :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_const).continuousAt.comp
      (ContinuousAt.comp (g := Inv.inv)
        (f := fun t : ℂ => lower_block_linear_action γ (τ + t • X)) hinv hden.continuousAt)
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  simp only [zero_smul, add_zero] at this
  exact this


private def theta_series_coefficient (M : ℕ) (c : derivation_rank_kernel_structure g M) (x : Fin g → Fin g → ℂ) : ℂ :=
  theta_series_zero_linear_term M (Matrix.of x) c

private theorem theta_series_differentiability_at_tau (field_ext_intro : theta_series_analyticity_gaussian_theta_transformations_3)
    (h_theta_transform_3 : theta_series_special_values_gaussian_theta_transformations_3) {M : ℕ} (c : derivation_rank_kernel_structure g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_imag τ) : DifferentiableAt ℂ (theta_series_coefficient M c) (Matrix.of.symm τ) := by
  have h_sum_elim_eq : theta_series_coefficient M c = fun x => generalized_theta_series_gaussian_theta_transformations M 1 (Matrix.of x) c :=
    funext fun x => (h_theta_transform_3 g M _ c).1
  rw [h_sum_elim_eq]
  exact ((field_ext_intro g M 1 c).2.2.1).differentiableAt
    (opaque_set_is_open.mem_nhds (show Matrix.of (Matrix.of.symm τ) ∈ positive_definite_imaginary_set g from
      unitary_of_special hτ))

private theorem has_deriv_at_directional {F : (Fin g → Fin g → ℂ) → ℂ} {x : Fin g → Fin g → ℂ}
    (hF : DifferentiableAt ℂ F x) (D : Fin g → Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => F (x + t • D)) (fderiv ℂ F x D) 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • D) D 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const D).const_add x
  have hF' : HasFDerivAt F (fderiv ℂ F x) (x + (0 : ℂ) • D) := by simpa using hF.hasFDerivAt
  exact hF'.comp_hasDerivAt (0 : ℂ) hl

private theorem eisenstein_series_derivative_formula (field_ext_intro : theta_series_analyticity_gaussian_theta_transformations_3) (h_theta_transform_3 : theta_series_special_values_gaussian_theta_transformations_3)
    {M : ℕ} (c : derivation_rank_kernel_structure g M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ)
    (p : upper_triangle_indices g) :
    theta_derivative_in_modular_direction M τ c p = fderiv ℂ (theta_series_coefficient M c) (Matrix.of.symm τ)
        (Matrix.of.symm (symmetric_single_entry_matrix p)) / (2 * Real.pi * I) := by
  unfold theta_derivative_in_modular_direction
  congr 1
  exact (has_deriv_at_directional (theta_series_differentiability_at_tau field_ext_intro h_theta_transform_3 c hτ) _).deriv


private theorem theta_transformation_deriv_identity (field_ext_intro : theta_series_analyticity_gaussian_theta_transformations_3) (h_theta_transform_3 : theta_series_special_values_gaussian_theta_transformations_3)
    (h_intro_assumption_3 : symplectic_action_well_definedness) {M : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M} {ζ : derivation_rank_kernel_structure g M → ℂ}
    (infimum_related_value : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_imag τ → ∃ h : ℂ,
      h ^ 2 = (lower_block_linear_action γ τ).det ∧
        ∀ c, theta_series_zero_linear_term M (fractional_linear_transformation γ τ) c = h * ζ c * theta_series_zero_linear_term M τ (σ c))
    {τ X : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) (hX : X.IsSymm)
    (c c₀ : derivation_rank_kernel_structure g M) :
    fderiv ℂ (theta_series_coefficient M c) (Matrix.of.symm (fractional_linear_transformation γ τ))
          (Matrix.of.symm (((lower_block_linear_action γ τ)⁻¹)ᵀ * X * (lower_block_linear_action γ τ)⁻¹)) *
        (ζ c₀ * theta_series_zero_linear_term M τ (σ c₀)) +
      theta_series_zero_linear_term M (fractional_linear_transformation γ τ) c *
        (ζ c₀ * fderiv ℂ (theta_series_coefficient M (σ c₀)) (Matrix.of.symm τ) (Matrix.of.symm X)) =
    fderiv ℂ (theta_series_coefficient M c₀) (Matrix.of.symm (fractional_linear_transformation γ τ))
          (Matrix.of.symm (((lower_block_linear_action γ τ)⁻¹)ᵀ * X * (lower_block_linear_action γ τ)⁻¹)) *
        (ζ c * theta_series_zero_linear_term M τ (σ c)) +
      theta_series_zero_linear_term M (fractional_linear_transformation γ τ) c₀ *
        (ζ c * fderiv ℂ (theta_series_coefficient M (σ c)) (Matrix.of.symm τ) (Matrix.of.symm X)) := by
  have homogeneous_form_eval_diophantine_approximation_main_2 := unitary_perturbation hτ hX
  have h_hom_bound := theta_kernel_has_deriv_at hγ hX hτ.1 (h_intro_assumption_3 g γ hγ τ hτ).1
    (homogeneous_form_eval_diophantine_approximation_main_2.mono fun t ht => ⟨(h_intro_assumption_3 g γ hγ _ ht).1, (h_intro_assumption_3 g γ hγ _ ht).2.1.1⟩)
  have hA : ∀ c, HasDerivAt
      (fun t : ℂ => theta_series_coefficient M c (Matrix.of.symm (fractional_linear_transformation γ (τ + t • X))))
      (fderiv ℂ (theta_series_coefficient M c) (Matrix.of.symm (fractional_linear_transformation γ τ))
        (Matrix.of.symm (((lower_block_linear_action γ τ)⁻¹)ᵀ * X * (lower_block_linear_action γ τ)⁻¹)))
      0 := by
    intro c
    have hd := theta_series_differentiability_at_tau field_ext_intro h_theta_transform_3 c (h_intro_assumption_3 g γ hγ τ hτ).2.1
    have hd' : HasFDerivAt (theta_series_coefficient M c)
        (fderiv ℂ (theta_series_coefficient M c) (Matrix.of.symm (fractional_linear_transformation γ τ)))
        (Matrix.of.symm (fractional_linear_transformation γ (τ + (0 : ℂ) • X))) := by
      simpa using hd.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℂ) h_hom_bound
  have hB : ∀ c, HasDerivAt
      (fun t : ℂ => theta_series_coefficient M c (Matrix.of.symm τ + t • Matrix.of.symm X))
      (fderiv ℂ (theta_series_coefficient M c) (Matrix.of.symm τ) (Matrix.of.symm X)) 0 :=
    fun c => has_deriv_at_directional (theta_series_differentiability_at_tau field_ext_intro h_theta_transform_3 c hτ) _
  have h1 := (hA c).mul ((hB (σ c₀)).const_mul (ζ c₀))
  have h2 := (hA c₀).mul ((hB (σ c)).const_mul (ζ c))
  have heq : (fun t : ℂ => theta_series_coefficient M c (Matrix.of.symm (fractional_linear_transformation γ (τ + t • X))) *
        (ζ c₀ * theta_series_coefficient M (σ c₀) (Matrix.of.symm τ + t • Matrix.of.symm X))) =ᶠ[𝓝 0]
      fun t : ℂ => theta_series_coefficient M c₀ (Matrix.of.symm (fractional_linear_transformation γ (τ + t • X))) *
        (ζ c * theta_series_coefficient M (σ c) (Matrix.of.symm τ + t • Matrix.of.symm X)) := by
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with t ht
    obtain ⟨h', -, h_theta_4⟩ := infimum_related_value _ ht
    change theta_series_zero_linear_term M (fractional_linear_transformation γ (τ + t • X)) c *
        (ζ c₀ * theta_series_zero_linear_term M (τ + t • X) (σ c₀)) =
      theta_series_zero_linear_term M (fractional_linear_transformation γ (τ + t • X)) c₀ *
        (ζ c * theta_series_zero_linear_term M (τ + t • X) (σ c))
    rw [h_theta_4, h_theta_4]
    ring
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  simpa [theta_series_coefficient] using this

private theorem theta_frame_transformation (field_ext_intro : theta_series_analyticity_gaussian_theta_transformations_3) (h_theta_transform_3 : theta_series_special_values_gaussian_theta_transformations_3)
    (h_intro_assumption_3 : symplectic_action_well_definedness) {M : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M} {ζ : derivation_rank_kernel_structure g M → ℂ}
    (zeta_nonneg : ∀ c, ζ c ≠ 0)
    (infimum_related_value : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_imag τ → ∃ h : ℂ,
      h ^ 2 = (lower_block_linear_action γ τ).det ∧
        ∀ c, theta_series_zero_linear_term M (fractional_linear_transformation γ τ) c = h * ζ c * theta_series_zero_linear_term M τ (σ c))
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) {c₁ : derivation_rank_kernel_structure g M}
    (hc₁ : theta_series_zero_linear_term M τ c₁ ≠ 0) {h : ℂ} (h_infimum : h ^ 2 = (lower_block_linear_action γ τ).det)
    (hθ : ∀ c, theta_series_zero_linear_term M (fractional_linear_transformation γ τ) c = h * ζ c * theta_series_zero_linear_term M τ (σ c))
    (f : Frame g M) :
    extended_frame_determinant M (fractional_linear_transformation γ τ) f =
      h ^ dimension_formula_g g * (∏ s, ζ (f s)) * extended_frame_determinant M τ (fun s => σ (f s)) := by
  have hQ : IsUnit (lower_block_linear_action γ τ).det := (h_intro_assumption_3 g γ hγ τ hτ).1
  have hden_2 : symmetric_positive_definite_imag (fractional_linear_transformation γ τ) := (h_intro_assumption_3 g γ hγ τ hτ).2.1
  have h_symm_apply_cancel : σ (σ.symm c₁) = c₁ := σ.apply_symm_apply c₁
  have hu0 : ζ (σ.symm c₁) * theta_series_zero_linear_term M τ (σ (σ.symm c₁)) ≠ 0 :=
    mul_ne_zero (zeta_nonneg _) (by rwa [h_symm_apply_cancel])
  obtain ⟨Q, q_zero_eq⟩ : ∃ Q, Q = lower_block_linear_action γ τ := ⟨_, rfl⟩
  rw [← q_zero_eq] at hQ h_infimum
  let a : upper_triangle_indices g → ℂ := fun p =>
    (fderiv ℂ (theta_series_coefficient M (σ.symm c₁)) (Matrix.of.symm (fractional_linear_transformation γ τ))
        (Matrix.of.symm (symmetric_single_entry_matrix p)) -
      h * ζ (σ.symm c₁) * fderiv ℂ (theta_series_coefficient M (σ (σ.symm c₁))) (Matrix.of.symm τ)
        (Matrix.of.symm (Qᵀ * symmetric_single_entry_matrix p * Q))) /
      (ζ (σ.symm c₁) * theta_series_zero_linear_term M τ (σ (σ.symm c₁)))
  have hcol : ∀ c p, fderiv ℂ (theta_series_coefficient M c) (Matrix.of.symm (fractional_linear_transformation γ τ))
      (Matrix.of.symm (symmetric_single_entry_matrix p)) =
      ζ c * (h * ∑ q, quadratic_map_matrix Q q p *
          fderiv ℂ (theta_series_coefficient M (σ c)) (Matrix.of.symm τ) (Matrix.of.symm (symmetric_single_entry_matrix q)) +
        theta_series_zero_linear_term M τ (σ c) * a p) := by
    intro c p
    have hXs : (Qᵀ * symmetric_single_entry_matrix p * Q).IsSymm := by
      simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, (symm_basis_is_symm p).eq]
    have hK : (Q⁻¹)ᵀ * (Qᵀ * symmetric_single_entry_matrix p * Q) * Q⁻¹ = symmetric_single_entry_matrix p := by
      have e1 : (Q⁻¹)ᵀ * Qᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hQ, Matrix.transpose_one]
      have e2 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hQ
      calc (Q⁻¹)ᵀ * (Qᵀ * symmetric_single_entry_matrix p * Q) * Q⁻¹
          = ((Q⁻¹)ᵀ * Qᵀ) * symmetric_single_entry_matrix p * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
        _ = symmetric_single_entry_matrix p := by rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
    have hrel := theta_transformation_deriv_identity field_ext_intro h_theta_transform_3 h_intro_assumption_3 hγ infimum_related_value hτ hXs c (σ.symm c₁)
    rw [← q_zero_eq, hK, hθ, hθ] at hrel
    have hsum : Matrix.of.symm (Qᵀ * symmetric_single_entry_matrix p * Q) =
        ∑ q, quadratic_map_matrix Q q p • Matrix.of.symm (symmetric_single_entry_matrix q) := by
      conv_lhs => rw [← symm_matrix_sum_decomposition hXs]
      rfl
    have hψ : ∀ c', fderiv ℂ (theta_series_coefficient M c') (Matrix.of.symm τ)
        (Matrix.of.symm (Qᵀ * symmetric_single_entry_matrix p * Q)) = ∑ q, quadratic_map_matrix Q q p *
          fderiv ℂ (theta_series_coefficient M c') (Matrix.of.symm τ) (Matrix.of.symm (symmetric_single_entry_matrix q)) := by
      intro c'
      rw [hsum, map_sum]
      simp
    rw [← hψ]
    simp only [a]
    have hz : ζ (σ.symm c₁) ≠ 0 := zeta_nonneg _
    have ht : theta_series_zero_linear_term M τ (σ (σ.symm c₁)) ≠ 0 := by rwa [h_symm_apply_cancel]
    field_simp
    linear_combination hrel
  let W : Matrix (Option (upper_triangle_indices g)) (Option (upper_triangle_indices g)) ℂ :=
    Matrix.of fun s t => t.elim (theta_series_zero_linear_term M τ (σ (f s)))
      fun q => theta_derivative_in_modular_direction M τ (σ (f s)) q
  let T : Matrix (Option (upper_triangle_indices g)) (Option (upper_triangle_indices g)) ℂ :=
    Matrix.of fun r t => t.elim (r.elim h fun _ => 0)
      fun p => r.elim (a p / (2 * Real.pi * I)) fun q => h * quadratic_map_matrix Q q p
  have left_kernel_of_one_minus_eps : (Matrix.of fun s t : Option (upper_triangle_indices g) =>
      t.elim (theta_series_zero_linear_term M (fractional_linear_transformation γ τ) (f s))
        fun p => theta_derivative_in_modular_direction M (fractional_linear_transformation γ τ) (f s) p) =
      Matrix.diagonal (fun s => ζ (f s)) * W * T := by
    rw [Matrix.mul_assoc]
    ext s t
    rw [Matrix.diagonal_mul]
    cases t with
    | none =>
      simp [Matrix.mul_apply, Fintype.sum_option, T, W, hθ]
      ring
    | some p =>
      simp only [Matrix.mul_apply, Fintype.sum_option, T, W, Matrix.of_apply,
        Option.elim_none, Option.elim_some, eisenstein_series_derivative_formula field_ext_intro h_theta_transform_3 _ hden_2,
        eisenstein_series_derivative_formula field_ext_intro h_theta_transform_3 _ hτ, hcol]
      have hs : ∑ i, fderiv ℂ (theta_series_coefficient M (σ (f s))) (Matrix.of.symm τ)
            (Matrix.of.symm (symmetric_single_entry_matrix i)) / (2 * Real.pi * I) * (h * quadratic_map_matrix Q i p) =
          h * (∑ q, quadratic_map_matrix Q q p * fderiv ℂ (theta_series_coefficient M (σ (f s))) (Matrix.of.symm τ)
            (Matrix.of.symm (symmetric_single_entry_matrix q))) / (2 * Real.pi * I) := by
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hs]
      ring
  have hT : T.det = h ^ (Fintype.card (upper_triangle_indices g) + 1) * Q.det ^ (g + 1) := by
    rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0, 0} (upper_triangle_indices g)) T]
    have h_reindex : Matrix.reindex (Equiv.optionEquivSumPUnit.{0, 0} (upper_triangle_indices g))
        (Equiv.optionEquivSumPUnit.{0, 0} (upper_triangle_indices g)) T =
        Matrix.fromBlocks (h • quadratic_map_matrix Q) 0 (Matrix.of fun _ p => a p / (2 * Real.pi * I))
          (Matrix.of fun _ _ => h) := by
      ext (i | i) (j | j) <;> simp [T]
    rw [h_reindex, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, general_map_det_eq_power]
    simp only [Matrix.det_unique, Matrix.of_apply]
    ring
  change (Matrix.of fun s t : Option (upper_triangle_indices g) =>
      t.elim (theta_series_zero_linear_term M (fractional_linear_transformation γ τ) (f s))
        fun p => theta_derivative_in_modular_direction M (fractional_linear_transformation γ τ) (f s) p).det = _ * _ * W.det
  rw [left_kernel_of_one_minus_eps, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hT, ← h_infimum, card_symm_pairs,
    dimension_formula_g]
  ring

theorem main_result_gaussian_theta_transformations_11 : main_implication_a_gaussian_theta_transformations := by
  intro h_intro_85 field_ext_intro h_theta_transform_3 h_intro_assumption_3 nonvanishing_period g M h2 hM γ hγ
  obtain ⟨σ, ζ, hζ, hT, infimum_related_value⟩ := h_intro_85 g M h2 hM γ hγ
  have zeta_nonneg : ∀ c, ζ c ≠ 0 := fun c h0 => by
    have h := hζ c
    rw [h0, zero_pow (by positivity)] at h
    exact zero_ne_one h
  refine ⟨σ, ζ, hζ, hT, fun τ hτ => ?_⟩
  obtain ⟨h, h_infimum, hθ⟩ := infimum_related_value τ hτ
  obtain ⟨c₁, hc₁⟩ := nonvanishing_period g M h2 hM τ hτ
  exact ⟨h, h_infimum, hθ, theta_frame_transformation field_ext_intro h_theta_transform_3 h_intro_assumption_3 hγ zeta_nonneg infimum_related_value hτ hc₁ h_infimum hθ⟩

end bounded_height_framework.gaussian_theta_transformations
