module
public import Proofs.symplectic_theta_determinant_2
public import Proofs.theta_quasi_periodicity
public import Proofs.gauss_summability_theta_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g M : ℕ}

private def theta_derivative_matrix (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → derivation_rank_kernel_structure g M) : Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  Matrix.of fun s t =>
    t.elim (theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I s)) fun j =>
      fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (I s)) z (Pi.single j 1)

private def block_matrix_construction_gaussian_theta_transformations (a : ℂ) (v : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  Matrix.of fun s t => s.elim (t.elim a v) fun i => t.elim 0 (A i)

private lemma block_matrix_det_formula (a : ℂ) (v : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    (block_matrix_construction_gaussian_theta_transformations a v A).det = A.det * a := by
  let e : Option (Fin g) ≃ Fin g ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit (Fin g)
  have h : block_matrix_construction_gaussian_theta_transformations a v A =
      (fromBlocks A 0 (Matrix.of fun (_ : PUnit.{1}) j => v j)
        (Matrix.of fun (_ : PUnit.{1}) (_ : PUnit.{1}) => a)).submatrix e e := by
    ext s t
    cases s <;> cases t <;> simp [block_matrix_construction_gaussian_theta_transformations, e]
  rw [h, det_submatrix_equiv_self, det_fromBlocks_zero₁₂]
  simp [Matrix.det_unique]

private lemma affine_map_has_fderiv (A : Matrix (Fin g) (Fin g) ℂ) (b z : Fin g → ℂ) :
    HasFDerivAt (fun w => A *ᵥ w + b) (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)) z :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).hasFDerivAt.add_const b

private lemma theta_transformation_det_relation {τ τ' : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ)
    (hτ' : symmetric_positive_definite_imag τ') (A : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ) (u : (Fin g → ℂ) → ℂ)
    (z₀ : Fin g → ℂ) (hu : DifferentiableAt ℂ u z₀)
    (hrel : ∀ z c, theta_series_with_shift_gaussian_theta_transformations_3 M τ' (A *ᵥ z + b) c = u z * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c)
    (I : Option (Fin g) → derivation_rank_kernel_structure g M) :
    extended_jacobian_determinant M τ' (A *ᵥ z₀ + b) I * A.det = u z₀ ^ (g + 1) * extended_jacobian_determinant M τ z₀ I := by
  have hd : ∀ {σ : Matrix (Fin g) (Fin g) ℂ}, symmetric_positive_definite_imag σ → ∀ c : derivation_rank_kernel_structure g M,
      Differentiable ℂ fun w => theta_series_with_shift_gaussian_theta_transformations_3 M σ w c :=
    fun hσ c => gaussian_integral_analysis.differentiability_of_complex_matrix_function hσ.2 c
  have hL : ∀ (c : derivation_rank_kernel_structure g M) (j : Fin g),
      fderiv ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ' (A *ᵥ z + b) c) z₀ (Pi.single j 1) =
        ∑ i, fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ' w c) (A *ᵥ z₀ + b) (Pi.single i 1) * A i j := by
    intro c j
    have h0 := ((hd hτ' c) (A *ᵥ z₀ + b)).hasFDerivAt.comp z₀ (affine_map_has_fderiv A b z₀)
    have h1 : HasFDerivAt (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ' (A *ᵥ z + b) c) _ z₀ := h0
    rw [h1.fderiv, ContinuousLinearMap.comp_apply]
    have boolean_component_weight : (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)) (Pi.single j 1) =
        ∑ i, A i j • (Pi.single i (1 : ℂ) : Fin g → ℂ) := by
      ext k
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
    rw [boolean_component_weight, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hR : ∀ (c : derivation_rank_kernel_structure g M) (j : Fin g),
      fderiv ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ' (A *ᵥ z + b) c) z₀ (Pi.single j 1) =
        u z₀ * fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c) z₀ (Pi.single j 1) +
          theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c * fderiv ℂ u z₀ (Pi.single j 1) := by
    intro c j
    rw [show (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ' (A *ᵥ z + b) c) =
        fun z => u z * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c from funext fun z => hrel z c,
      fderiv_fun_mul hu ((hd hτ c) z₀)]
    simp
  have h_matrix_def : theta_derivative_matrix M τ' (A *ᵥ z₀ + b) I * block_matrix_construction_gaussian_theta_transformations 1 0 A =
      theta_derivative_matrix M τ z₀ I *
        block_matrix_construction_gaussian_theta_transformations (u z₀) (fun j => fderiv ℂ u z₀ (Pi.single j 1)) (u z₀ • 1) := by
    ext s t
    cases t with
    | none =>
      simp [Matrix.mul_apply, Fintype.sum_option, block_matrix_construction_gaussian_theta_transformations, theta_derivative_matrix, hrel]
      ring
    | some j =>
      have e1 : (theta_derivative_matrix M τ' (A *ᵥ z₀ + b) I * block_matrix_construction_gaussian_theta_transformations 1 0 A) s (some j) =
          fderiv ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ' (A *ᵥ z + b) (I s)) z₀ (Pi.single j 1) := by
        rw [hL]
        simp [Matrix.mul_apply, Fintype.sum_option, block_matrix_construction_gaussian_theta_transformations, theta_derivative_matrix]
      have e2 : (theta_derivative_matrix M τ z₀ I *
          block_matrix_construction_gaussian_theta_transformations (u z₀) (fun j => fderiv ℂ u z₀ (Pi.single j 1)) (u z₀ • 1)) s (some j) =
          u z₀ * fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (I s)) z₀ (Pi.single j 1) +
            theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ (I s) * fderiv ℂ u z₀ (Pi.single j 1) := by
        simp [Matrix.mul_apply, Fintype.sum_option, block_matrix_construction_gaussian_theta_transformations, theta_derivative_matrix,
          Matrix.one_apply]
        ring
      rw [e1, e2, hR]
  have := congrArg Matrix.det h_matrix_def
  rw [det_mul, det_mul, block_matrix_det_formula, block_matrix_det_formula, det_smul, det_one] at this
  simp only [Fintype.card_fin, mul_one] at this
  change (theta_derivative_matrix M τ' (A *ᵥ z₀ + b) I).det * A.det =
    u z₀ ^ (g + 1) * (theta_derivative_matrix M τ z₀ I).det
  rw [this]
  ring

private def theta_lattice_factor (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  exp (-(Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ))) -
    2 * Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z))

private lemma theta_lattice_factor_differentiable (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (p : Fin g → ℤ) : Differentiable ℂ (theta_lattice_factor M τ p) := by
  unfold theta_lattice_factor
  simp only [dotProduct]
  fun_prop

private lemma theta_quasi_periodicity_gaussian_theta_transformations_2 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : 0 < M) (p q : Fin g → ℤ) (z : Fin g → ℂ) (c : derivation_rank_kernel_structure g M) :
    theta_series_with_shift_gaussian_theta_transformations_3 M τ (z + (M : ℂ) • shift_vector τ p q) c =
      theta_lattice_factor M τ p z * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_det_bound : (M : ℂ) • shift_vector τ p q =
      shift_vector τ (fun j => (M : ℤ) * p j) (fun j => (M : ℤ) * q j) := by
    ext k
    simp only [shift_vector, Pi.smul_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      smul_eq_mul]
    push_cast
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h_det_bound, theta_quasi_periodicity_main g M τ z _ _ c hτ]
  have h1 : ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M) =
      ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z) + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have h2 : ((fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ fun j => (((M : ℤ) * q j : ℤ) : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    simp only [dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have key : ∀ (a X : ℂ) (n₁ n₂ : ℤ), exp (a - 2 * Real.pi * I * (X + n₁) + 2 * Real.pi * I * n₂) =
      exp (a - 2 * Real.pi * I * X) := by
    intro a X n₁ n₂
    rw [show a - 2 * Real.pi * I * (X + n₁) + 2 * Real.pi * I * n₂ =
        (a - 2 * Real.pi * I * X) + ((n₂ - n₁ : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [h1, h2, key]
  rfl

private lemma positive_definite_halves {ι : Type} [DecidableEq ι] {γ : Matrix ι ι ℤ}
    (h : congruent_identity_mod_n (M * 2) γ) : congruent_identity_mod_n M γ :=
  fun i j => dvd_trans (by push_cast; exact Dvd.intro 2 rfl) (h i j)

theorem main_modular_form_result (hB : theta_modular_transformation_gaussian_theta_transformations_3)
    (hE : theta_equivalence_periodic) (h_inj_result : existence_differentiable_theta_correspondence) (h_applied_result : continuous_theta_map_quasi_periodicity)
    (h_periodic_affine : periodic_differentiable_is_affine) (hInj : theta_proportional_implies_lattice_shift) (left_kernel_of_one_minus_eps : affine_theta_implies_symplectic)
    (hT : theta_transformation_property_gaussian_theta_transformations_2) (hC : theta_constant_nonvanishing_reduction)
    (hV : theta_nonvanishing_gaussian_theta_transformations_4) (hS : symplectic_theta_determinant_condition_gaussian_theta_transformations_3) :
    invariant_equality_conjecture := by
  intro g
  obtain ⟨K₁, hK₁, hN⟩ := symplectic_reduction_modular_existence hB hE h_inj_result h_applied_result h_periodic_affine hInj left_kernel_of_one_minus_eps g
  obtain ⟨K₂, hK₂, hT'⟩ := hT g 2 le_rfl
  obtain ⟨K₃, hK₃, hS'⟩ := hS g
  refine ⟨2 * K₁ * K₂ * K₃, by positivity,
    fun M hM log_height_division_bound I τ₁ τ₂ z₁ z₂ s₁ t₁ s₂ t₂ h₁ h₂ heq => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K₁ * K₂ * K₃, by ring⟩ log_height_division_bound
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  have hs : ∀ c, s₁ * theta_series_zero_linear_term M τ₁ c = s₂ * theta_series_zero_linear_term M τ₂ c := fun c => by
    simpa [sum_elim_linear_map_gaussian_theta_transformations_3, eval_tau_at_c] using congrFun heq (Sum.inl c)
  have ht : ∀ c, t₁ * theta_series_with_shift_gaussian_theta_transformations_3 M τ₁ z₁ c = t₂ * theta_series_with_shift_gaussian_theta_transformations_3 M τ₂ z₂ c := fun c => by
    simpa [sum_elim_linear_map_gaussian_theta_transformations_3] using congrFun heq (Sum.inr c)
  let c₀ : derivation_rank_kernel_structure g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  have h_ideal_membership_4 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_imag τ → ∃ c, theta_series_zero_linear_term M τ c ≠ 0 :=
    fun τ hτ =>
    (hC g 2 M τ c₀ le_rfl hM h2 hτ).imp fun _ h => h.2
  have h_sum_elim_eq : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), symmetric_positive_definite_imag τ →
      ∃ c, theta_series_with_shift_gaussian_theta_transformations_3 M τ z c ≠ 0 := by
    intro τ z hτ
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    exact hV g M τ z hM2 hτ (funext fun c => by simpa [theta_function_gaussian_theta_transformations_3] using hcon c)
  by_cases hs₁ : s₁ = 0
  · have hs₂ : s₂ = 0 := by
      obtain ⟨c, hc⟩ := h_ideal_membership_4 τ₂ h₂
      have := hs c
      rw [hs₁, zero_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hc
    simp [hs₁, hs₂]
  by_cases hs₂ : s₂ = 0
  · obtain ⟨c, hc⟩ := h_ideal_membership_4 τ₁ h₁
    have := hs c
    rw [hs₂, zero_mul] at this
    exact absurd ((mul_eq_zero.mp this).resolve_right hc) hs₁
  by_cases ht₁ : t₁ = 0
  · have ht₂ : t₂ = 0 := by
      obtain ⟨c, hc⟩ := h_sum_elim_eq τ₂ z₂ h₂
      have := ht c
      rw [ht₁, zero_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hc
    simp [ht₁, ht₂]
  by_cases ht₂ : t₂ = 0
  · obtain ⟨c, hc⟩ := h_sum_elim_eq τ₁ z₁ h₁
    have := ht c
    rw [ht₂, zero_mul] at this
    exact absurd ((mul_eq_zero.mp this).resolve_right hc) ht₁
  have h_kappa_2 : theta_series_zero_linear_term M τ₂ = (s₁ / s₂) • theta_series_zero_linear_term M τ₁ := by
    funext c
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hs₂]
    linear_combination (-1 : ℂ) * hs c
  have log_height_div : theta_proportional_gaussian_theta_transformations_2 M τ₁ τ₂ := ⟨s₁ / s₂, div_ne_zero hs₁ hs₂, h_kappa_2⟩
  obtain ⟨γ, hγ, hcong, hτ⟩ :=
    hN M hM (dvd_trans ⟨K₂ * K₃, by ring⟩ log_height_division_bound) τ₁ τ₂ h₁ h₂ log_height_div
  obtain ⟨ε, h_epsilon_bound_2, h_epsilon⟩ := hT' M hM (dvd_trans ⟨2 * K₁ * K₃, by ring⟩ log_height_division_bound) h2 γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := h_epsilon τ₁ h₁
  subst hτ
  have key : ∀ c, h 0 * ε c = s₁ / s₂ := by
    intro c
    obtain ⟨c', h_c_prime, kernel_nonzero⟩ := hC g 2 M τ₁ c le_rfl hM h2 h₁
    have e₁ := congrFun h_kappa_2 c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [theta_series_zero_linear_term, Pi.smul_apply, smul_eq_mul] at e₁ kernel_nonzero
    rw [h_epsilon_bound_2 c c' h_c_prime]
    apply mul_right_cancel₀ kernel_nonzero
    rw [← e₁, e₂]
  obtain ⟨u, h_u_exists_2⟩ : ∃ u : (Fin g → ℂ) → ℂ, u = fun z => h z * (s₁ / s₂ / h 0) := ⟨_, rfl⟩
  have hu : ∀ z c, theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ₁) (A *ᵥ z) c =
      u z * theta_series_with_shift_gaussian_theta_transformations_3 M τ₁ z c := by
    intro z c
    rw [hθ z c, h_u_exists_2]
    simp only
    rw [← key c]
    field_simp [hh 0]
  have hu0 : u 0 = s₁ / s₂ := by
    rw [h_u_exists_2]
    simp only
    field_simp [hh 0]
  have det_bound_divisibility : (s₁ / s₂) ^ 2 * A.det = 1 := by
    have := hS' M hM (dvd_trans ⟨2 * K₁ * K₂, by ring⟩ log_height_division_bound) γ hγ
      (positive_definite_halves hcong) τ₁ h₁ A u hu
    rwa [hu0] at this
  have hdet' : s₁ ^ 2 * A.det = s₂ ^ 2 := by
    rw [div_pow, div_mul_eq_mul_div, div_eq_one_iff_eq (pow_ne_zero 2 hs₂)] at det_bound_divisibility
    exact det_bound_divisibility
  have hA : A.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at det_bound_divisibility
    exact zero_ne_one det_bound_divisibility
  have u_ne_zero_3 : ∀ z, u z ≠ 0 := fun z => h_u_exists_2 ▸
    mul_ne_zero (hh z) (div_ne_zero (div_ne_zero hs₁ hs₂) (hh 0))
  set w := A⁻¹ *ᵥ z₂ with h_w_def
  have hw : A *ᵥ w = z₂ := by
    rw [h_w_def, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]
  have h_const_apply : ∀ c, theta_series_with_shift_gaussian_theta_transformations_3 M τ₁ w c = (t₁ / (t₂ * u w)) * theta_series_with_shift_gaussian_theta_transformations_3 M τ₁ z₁ c := by
    intro c
    have e := ht c
    rw [← hw, hu] at e
    field_simp [ht₂, u_ne_zero_3 w]
    linear_combination (-1 : ℂ) * e
  obtain ⟨p, q, hpq⟩ := hInj g M τ₁ z₁ w hM2 h₁
    ⟨t₁ / (t₂ * u w), div_ne_zero ht₁ (mul_ne_zero ht₂ (u_ne_zero_3 w)),
      funext fun c => by simpa [theta_function_gaussian_theta_transformations_3] using h_const_apply c⟩
  have h_det_bound : ∀ z c, theta_series_with_shift_gaussian_theta_transformations_3 M τ₁ (1 *ᵥ z + (M : ℂ) • shift_vector τ₁ p q) c =
      theta_lattice_factor M τ₁ p z * theta_series_with_shift_gaussian_theta_transformations_3 M τ₁ z c := by
    intro z c
    rw [one_mulVec]
    exact theta_quasi_periodicity_gaussian_theta_transformations_2 h₁.1 hM p q z c
  have hud : DifferentiableAt ℂ u w := by
    obtain ⟨c, hc⟩ := h_sum_elim_eq τ₁ w h₁
    have h_gaussian_diff := gaussian_integral_analysis.differentiability_of_complex_matrix_function h₁.2 c
    have h_diff_complex := gaussian_integral_analysis.differentiability_of_complex_matrix_function h₂.2 c
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ z in nhds w, theta_series_with_shift_gaussian_theta_transformations_3 M τ₁ z c ≠ 0 :=
      (h_gaussian_diff w).continuousAt.eventually_ne hc
    have hq : DifferentiableAt ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ₁) (A *ᵥ z) c *
        (theta_series_with_shift_gaussian_theta_transformations_3 M τ₁ z c)⁻¹) w := by
      have ha : DifferentiableAt ℂ
          (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ₁) (A *ᵥ z + 0) c) w :=
        (h_diff_complex _).comp w (affine_map_has_fderiv A 0 w).differentiableAt
      simp only [add_zero] at ha
      exact ha.mul ((h_gaussian_diff w).inv hc)
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with z hz
    rw [hu z c, mul_inv_cancel_right₀ hz]
  have analytic_function_properties := theta_transformation_det_relation h₁ h₂ A 0 u w hud (fun z c => by rw [add_zero]; exact hu z c) I
  have majorant_and_smoothness := theta_transformation_det_relation h₁ h₁ 1 ((M : ℂ) • shift_vector τ₁ p q) _ z₁
    ((theta_lattice_factor_differentiable M τ₁ p) z₁) h_det_bound I
  rw [add_zero, hw] at analytic_function_properties
  rw [one_mulVec, ← hpq, det_one, mul_one] at majorant_and_smoothness
  have ht' : t₁ = t₂ * u w * theta_lattice_factor M τ₁ p z₁ := by
    obtain ⟨c, hc⟩ := h_sum_elim_eq τ₁ z₁ h₁
    have e := ht c
    have e2 : theta_series_with_shift_gaussian_theta_transformations_3 M τ₁ w c = theta_lattice_factor M τ₁ p z₁ * theta_series_with_shift_gaussian_theta_transformations_3 M τ₁ z₁ c := by
      rw [hpq]
      exact theta_quasi_periodicity_gaussian_theta_transformations_2 h₁.1 hM p q z₁ c
    rw [← hw, hu, e2] at e
    apply mul_right_cancel₀ hc
    linear_combination e
  rw [ht']
  linear_combination (t₂ ^ (g + 1) * extended_jacobian_determinant M (numerator_block γ τ₁) z₂ I) * hdet' -
    (t₂ ^ (g + 1) * s₁ ^ 2) * analytic_function_properties - (t₂ ^ (g + 1) * s₁ ^ 2 * u w ^ (g + 1)) * majorant_and_smoothness

end bounded_height_framework.gaussian_theta_transformations
