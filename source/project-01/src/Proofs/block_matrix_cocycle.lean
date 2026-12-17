module
public import Proofs.gaussian_theta_transformations_8

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g M : ℕ}

private def unitary_equivalence_property (M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  ∃ (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ζ : derivation_rank_kernel_structure g M → ℂ),
    (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ∃ h : ℂ, h ^ 2 = (lower_block_linear_action γ τ).det ∧
        ∀ c, theta_series_zero_linear_term M (fractional_linear_transformation γ τ) c = h * ζ c * theta_series_zero_linear_term M τ (σ c)

private lemma block_product_lower_left (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₁ * γ₂).toBlocks₂₁ = γ₁.toBlocks₂₁ * γ₂.toBlocks₁₁ + γ₁.toBlocks₂₂ * γ₂.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma block_product_lower_right (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₁ * γ₂).toBlocks₂₂ = γ₁.toBlocks₂₁ * γ₂.toBlocks₁₂ + γ₁.toBlocks₂₂ * γ₂.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma int_matrix_map_mul_matrix_quadratic_forms_2 {R : Type*} [Ring R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

private lemma int_cast_map_add {R : Type*} [Ring R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    (A + B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) + B.map (Int.cast : ℤ → R) :=
  Matrix.map_add _ (fun a b => Int.cast_add a b) A B

private lemma bottom_block_cocycle_product (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hD : IsUnit (lower_block_linear_action γ₂ τ).det) :
    lower_block_linear_action (γ₁ * γ₂) τ =
      lower_block_linear_action γ₁ (fractional_linear_transformation γ₂ τ) * lower_block_linear_action γ₂ τ := by
  have hinv : (lower_block_linear_action γ₂ τ)⁻¹ * lower_block_linear_action γ₂ τ = 1 :=
    Matrix.nonsing_inv_mul _ hD
  have key : ∀ C E N D : Matrix (Fin g) (Fin g) ℂ, D⁻¹ * D = 1 →
      (C * (N * D⁻¹) + E) * D = C * N + E * D := by
    intro C E N D h
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]
  rw [show lower_block_linear_action γ₁ (fractional_linear_transformation γ₂ τ) * lower_block_linear_action γ₂ τ =
    (γ₁.toBlocks₂₁.map (Int.cast : ℤ → ℂ) *
      (upper_block_linear_action γ₂ τ * (lower_block_linear_action γ₂ τ)⁻¹) +
        γ₁.toBlocks₂₂.map (Int.cast : ℤ → ℂ)) * lower_block_linear_action γ₂ τ from rfl,
    key _ _ _ _ hinv]
  simp only [lower_block_linear_action, upper_block_linear_action, block_product_lower_left, block_product_lower_right,
    int_cast_map_add, int_matrix_map_mul_matrix_quadratic_forms_2, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

private lemma bottom_block_identity_eval (τ : Matrix (Fin g) (Fin g) ℂ) :
    lower_block_linear_action (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = 1 := by
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j; simp [toBlocks₂₁]
  have blocks_eq : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j; simp [toBlocks₂₂, Matrix.one_apply]
  simp [lower_block_linear_action, h21, blocks_eq]

private lemma bottom_right_block_identity_eval (τ : Matrix (Fin g) (Fin g) ℂ) :
    fractional_linear_transformation (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have hd_one_one : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j; simp [toBlocks₁₁, Matrix.one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j; simp [toBlocks₁₂]
  simp [fractional_linear_transformation, bottom_block_identity_eval, upper_block_linear_action, hd_one_one, h12]

private lemma norm_exp_pure_imaginary {z : ℂ} (hz : z.re = 0) : ‖exp z‖ = 1 := by
  rw [Complex.norm_exp, hz, Real.exp_zero]

private lemma unit_norm_complex_square_root (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ w : ℂ, w ^ 2 = z ∧ ‖w‖ = 1 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  refine ⟨w, hw, ?_⟩
  have h2 : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, hw, hz]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).mp h2

private def int_mod_to_fin_gaussian_theta_transformations_5 (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) : Fin g → Fin M :=
  fun j => ⟨(u j % M).toNat, by
    have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (u j) (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

private lemma int_mod_to_fin_cast_eq (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    ((int_mod_to_fin_gaussian_theta_transformations_5 M hM u j : ℕ) : ℤ) = u j - M * (u j / M) := by
  have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
  simp only [int_mod_to_fin_gaussian_theta_transformations_5]
  rw [Int.toNat_of_nonneg h1, Int.emod_def]

private lemma real_div_decomposition (hM : 0 < M) (u : Fin g → ℤ) :
    (fun j => (u j : ℝ) / M) =
      (fun j => ((int_mod_to_fin_gaussian_theta_transformations_5 M hM u j : ℕ) : ℝ) / M) + fun j => ((u j / M : ℤ) : ℝ) := by
  funext j
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h := congrArg (fun x : ℤ => (x : ℝ)) (int_mod_to_fin_cast_eq hM u j)
  simp only [Int.cast_natCast, Int.cast_sub, Int.cast_mul] at h
  simp only [Pi.add_apply, h]
  field_simp
  ring

private lemma mod_congruence_implies_divisibility (hM : 0 < M) {u u' : Fin g → ℤ}
    (h : int_mod_to_fin_gaussian_theta_transformations_5 M hM u = int_mod_to_fin_gaussian_theta_transformations_5 M hM u') (j : Fin g) : (M : ℤ) ∣ u j - u' j := by
  have h1 := congrArg (fun w => ((w j : ℕ) : ℤ)) h
  simp only [int_mod_to_fin_cast_eq] at h1
  exact ⟨u j / M - u' j / M, by rw [mul_sub]; linarith⟩

private lemma fin_vec_eq_mod_M {a a' : Fin g → Fin M}
    (h : ∀ j, (M : ℤ) ∣ ((a j : ℕ) : ℤ) - ((a' j : ℕ) : ℤ)) : a = a' := by
  funext j
  apply Fin.ext
  have infimum_related_value := Int.modEq_iff_dvd.mpr (h j)
  unfold Int.ModEq at infimum_related_value
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a' j).isLt),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a j).isLt)] at infimum_related_value
  exact_mod_cast infimum_related_value.symm

private lemma exp_complex_unit_norm (x : ℝ) : ‖exp (2 * Real.pi * I * (x : ℂ))‖ = 1 :=
  norm_exp_pure_imaginary (by simp)

private lemma theta_factorization (hS : theta_quasi_periodicity_and_lattice_sum) (hM : 0 < M) (u v : Fin g → ℤ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      theta_series_with_shift_gaussian_theta_transformations_2 τ (fun j => (u j : ℝ) / M) (fun j => (v j : ℝ) / M) =
        ζ * theta_series_zero_linear_term M τ (int_mod_to_fin_gaussian_theta_transformations_5 M hM u, int_mod_to_fin_gaussian_theta_transformations_5 M hM v) := by
  obtain ⟨hshift, -, hconst⟩ := hS g
  refine ⟨exp (2 * Real.pi * I * ((fun j => ((int_mod_to_fin_gaussian_theta_transformations_5 M hM u j : ℕ) : ℝ) / M) ⬝ᵥ
    fun j => ((v j / M : ℤ) : ℝ) : ℝ)), exp_complex_unit_norm _, fun τ => ?_⟩
  have h1 := (hshift τ (fun j => ((int_mod_to_fin_gaussian_theta_transformations_5 M hM u j : ℕ) : ℝ) / M)
    (fun j => (v j : ℝ) / M) (fun j => u j / M)).1
  have h2 := (hshift τ (fun j => ((int_mod_to_fin_gaussian_theta_transformations_5 M hM u j : ℕ) : ℝ) / M)
    (fun j => ((int_mod_to_fin_gaussian_theta_transformations_5 M hM v j : ℕ) : ℝ) / M) (fun j => v j / M)).2
  rw [hconst, real_div_decomposition hM u, h1, real_div_decomposition hM v, h2]

private lemma metaplectic_property_from_data (hS : theta_quasi_periodicity_and_lattice_sum) (hM : 0 < M)
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (u v : derivation_rank_kernel_structure g M → Fin g → ℤ)
    (hinj : ∀ c c', (∀ j, (M : ℤ) ∣ u c j - u c' j) → (∀ j, (M : ℤ) ∣ v c j - v c' j) → c = c')
    (h_q_4 : derivation_rank_kernel_structure g M → ℂ) (h_36 : ∀ c, ‖h_q_4 c‖ = 1)
    (hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ∃ h : ℂ, h ^ 2 = (lower_block_linear_action γ τ).det ∧ ∀ c,
        theta_series_zero_linear_term M (fractional_linear_transformation γ τ) c =
          h * h_q_4 c * theta_series_with_shift_gaussian_theta_transformations_2 τ (fun j => (u c j : ℝ) / M) (fun j => (v c j : ℝ) / M)) :
    unitary_equivalence_property M γ := by
  choose ζ₁ hζ₁ h_main_bound_3 using fun c => theta_factorization hS hM (u c) (v c)
  have coeff_zero_injective : Function.Injective
      fun c => (int_mod_to_fin_gaussian_theta_transformations_5 M hM (u c), int_mod_to_fin_gaussian_theta_transformations_5 M hM (v c)) := by
    intro c c' hcc
    simp only [Prod.mk.injEq] at hcc
    exact hinj c c' (mod_congruence_implies_divisibility hM hcc.1) (mod_congruence_implies_divisibility hM hcc.2)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp coeff_zero_injective), fun c => h_q_4 c * ζ₁ c,
    fun c => by rw [norm_mul, h_36, hζ₁, one_mul], fun τ hτ => ?_⟩
  obtain ⟨h, hh, hc⟩ := hθ τ hτ
  refine ⟨h, hh, fun c => ?_⟩
  rw [hc, h_main_bound_3, Equiv.ofBijective_apply]
  ring

private lemma metaplectic_mul (h_intro_assumption_3 : symplectic_action_well_definedness)
    {γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (h₁ : γ₁ ∈ symplecticGroup (Fin g) ℤ)
    (h₂ : γ₂ ∈ symplecticGroup (Fin g) ℤ) (P₁ : unitary_equivalence_property M γ₁)
    (P₂ : unitary_equivalence_property M γ₂) : unitary_equivalence_property M (γ₁ * γ₂) := by
  obtain ⟨σ₁, ζ₁, hζ₁, hθ₁⟩ := P₁
  obtain ⟨σ₂, ζ₂, hζ₂, h_inv_eq⟩ := P₂
  refine ⟨σ₁.trans σ₂, fun c => ζ₁ c * ζ₂ (σ₁ c),
    fun c => by rw [norm_mul, hζ₁, hζ₂, one_mul], fun τ hτ => ?_⟩
  obtain ⟨d_bound, hS₂, hcomp⟩ := h_intro_assumption_3 g γ₂ h₂ τ hτ
  obtain ⟨k₁, hk₁, hc₁⟩ := hθ₁ _ hS₂
  obtain ⟨k₂, hk₂, hc₂⟩ := h_inv_eq τ hτ
  refine ⟨k₁ * k₂, ?_, fun c => ?_⟩
  · rw [mul_pow, hk₁, hk₂, ← Matrix.det_mul, bottom_block_cocycle_product _ _ _ d_bound]
  · rw [hcomp γ₁ h₁, hc₁, hc₂, Equiv.trans_apply]
    ring

private lemma metaplectic_inv (h_intro_assumption_3 : symplectic_action_well_definedness)
    {γ γ' : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ) (hmul : γ * γ' = 1) (P : unitary_equivalence_property M γ) :
    unitary_equivalence_property M γ' := by
  obtain ⟨σ, ζ, hζ, hθ⟩ := P
  refine ⟨σ.symm, fun c => (ζ (σ.symm c))⁻¹, fun c => by rw [norm_inv, hζ, inv_one],
    fun τ hτ => ?_⟩
  obtain ⟨hD', hS', hcomp⟩ := h_intro_assumption_3 g γ' hγ' τ hτ
  obtain ⟨k, hk, hc⟩ := hθ _ hS'
  have h_rk_apply : fractional_linear_transformation γ (fractional_linear_transformation γ' τ) = τ := by
    rw [← hcomp γ hγ, hmul, bottom_right_block_identity_eval]
  have hden := congrArg Matrix.det (bottom_block_cocycle_product γ γ' τ hD')
  rw [hmul, bottom_block_identity_eval, Matrix.det_one, Matrix.det_mul, ← hk] at hden
  have transition_matrix_existence : k ≠ 0 := by
    rintro rfl
    simp at hden
  refine ⟨k⁻¹, ?_, fun c => ?_⟩
  · rw [inv_pow]
    exact (eq_inv_of_mul_eq_one_right hden.symm).symm
  · have hz : ζ (σ.symm c) ≠ 0 := by
      intro h0
      have := hζ (σ.symm c)
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have := hc (σ.symm c)
    rw [h_rk_apply, Equiv.apply_symm_apply] at this
    rw [this]
    field_simp

private lemma metaplectic_identity :
    unitary_equivalence_property M (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
  ⟨Equiv.refl _, fun _ => 1, fun _ => norm_one, fun τ _ => ⟨1, by
    rw [bottom_block_identity_eval, Matrix.det_one, one_pow], fun c => by
    rw [bottom_right_block_identity_eval, Equiv.refl_apply, one_mul, one_mul]⟩⟩

private lemma J_action_on_tau (τ : Matrix (Fin g) (Fin g) ℂ) :
    fractional_linear_transformation (J (Fin g) ℤ) τ = -τ⁻¹ := by
  have h : (-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = -1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  simp [fractional_linear_transformation, upper_block_linear_action, lower_block_linear_action, Matrix.J, h]

private lemma J_dual_action_on_tau (τ : Matrix (Fin g) (Fin g) ℂ) :
    lower_block_linear_action (J (Fin g) ℤ) τ = τ := by
  simp [lower_block_linear_action, Matrix.J]

private lemma metaplectic_J (hInv : theta_modular_transformation_gaussian_theta_transformations_2) (hS : theta_quasi_periodicity_and_lattice_sum)
    (hM : 0 < M) : unitary_equivalence_property M (J (Fin g) ℤ) := by
  obtain ⟨w, hw, hw1⟩ := unit_norm_complex_square_root (I ^ g) (by simp)
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw1
  refine metaplectic_property_from_data hS hM _ (fun c j => ((c.2 j : ℕ) : ℤ))
    (fun c j => -((c.1 j : ℕ) : ℤ)) (fun c c' h1 h2 => ?_)
    (fun c => w⁻¹ * exp (2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℝ) / M) ⬝ᵥ
      (fun j => ((c.2 j : ℕ) : ℝ) / M) : ℝ))) (fun c => ?_) (fun τ hτ => ?_)
  · refine Prod.ext (fin_vec_eq_mod_M fun j => ?_) (fin_vec_eq_mod_M h1)
    have := (h2 j).neg_right
    convert this using 1
    ring
  · rw [norm_mul, norm_inv, hw1, exp_complex_unit_norm, inv_one, one_mul]
  · obtain ⟨h, hh, hθ⟩ := hInv g τ hτ
    refine ⟨h * w, ?_, fun c => ?_⟩
    · rw [J_dual_action_on_tau, mul_pow, hh, hw, ← neg_smul, Matrix.det_smul, Fintype.card_fin,
        mul_comm, ← mul_assoc, ← mul_pow]
      simp
    · rw [J_action_on_tau, (hS g).2.2, hθ]
      have e1 : (fun j => (((c.2 j : ℕ) : ℤ) : ℝ) / M) = fun j => ((c.2 j : ℕ) : ℝ) / M := by
        funext j
        simp
      have e2 : (fun j => ((-((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M) =
          -fun j => ((c.1 j : ℕ) : ℝ) / M := by
        funext j
        simp [neg_div]
      rw [e1, e2]
      field_simp

private lemma upper_triangular_action (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    fractional_linear_transformation (fromBlocks 1 B 0 1) τ = τ + B.map (Int.cast : ℤ → ℂ) := by
  simp [fractional_linear_transformation, upper_block_linear_action, lower_block_linear_action]

private lemma upper_triangular_dual (B : Matrix (Fin g) (Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : lower_block_linear_action (fromBlocks 1 B 0 1) τ = 1 := by
  simp [lower_block_linear_action]

private lemma mat_vec_div_compat (L : Matrix (Fin g) (Fin g) ℤ) (w : Fin g → ℤ) :
    L.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (w j : ℝ) / M) = fun j => ((L *ᵥ w) j : ℝ) / M := by
  funext j
  simp only [mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div,
    mul_div_assoc]

private lemma metaplectic_upper_triangular (h_symplectic_invariance : theta_shift_by_integer_matrix) (hS : theta_quasi_periodicity_and_lattice_sum)
    (hM2 : 2 ∣ M) (hM : 0 < M) (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) :
    unitary_equivalence_property M (fromBlocks 1 B 0 1) := by
  obtain ⟨m, rfl⟩ := hM2
  have hm : (m : ℝ) ≠ 0 := by
    have : 0 < m := by omega
    positivity
  refine metaplectic_property_from_data hS hM _ (fun c j => ((c.1 j : ℕ) : ℤ))
    (fun c j => ((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j)
    (fun c c' h1 h2 => ?_) (fun c => exp (-(Real.pi * I *
      (((fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) ⬝ᵥ B.map (Int.cast : ℤ → ℝ) *ᵥ
        (fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) : ℝ) +
      ((fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))))
    (fun c => norm_exp_pure_imaginary (by simp))
    (fun τ hτ => ⟨1, by rw [upper_triangular_dual, Matrix.det_one, one_pow], fun c => ?_⟩)
  · obtain ⟨a, b⟩ := c
    obtain ⟨a', b'⟩ := c'
    have ha : a = a' := fin_vec_eq_mod_M h1
    subst ha
    refine Prod.ext rfl (fin_vec_eq_mod_M fun j => ?_)
    convert h2 j using 1
    ring
  · have e1 : (fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / ((2 * m : ℕ) : ℝ)) =
        fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) := by
      funext j
      simp
    have e2 : (fun j => ((((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j +
        m * B j j : ℤ) : ℝ) / ((2 * m : ℕ) : ℝ)) =
        (fun j => ((c.2 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) + B.map (Int.cast : ℤ → ℝ) *ᵥ
          (fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) + fun j => (B j j : ℝ) / 2 := by
      funext j
      simp only [Pi.add_apply, mulVec, dotProduct, Matrix.map_apply, Int.cast_add, Int.cast_sum,
        Int.cast_mul, Int.cast_natCast, add_div, Finset.sum_div, mul_div_assoc]
      push_cast
      field_simp
    rw [upper_triangular_action, (hS g).2.2, h_symplectic_invariance g τ hτ B hB, one_mul, e1, e2]

private lemma left_inverse_mod_cancel (L K : Matrix (Fin g) (Fin g) ℤ) (hKL : K * L = 1)
    (x y : Fin g → ℤ) (h : ∀ j, (M : ℤ) ∣ (L *ᵥ x) j - (L *ᵥ y) j) (j : Fin g) :
    (M : ℤ) ∣ x j - y j := by
  have e : x - y = K *ᵥ (L *ᵥ x - L *ᵥ y) := by
    rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec, hKL, Matrix.one_mulVec]
  have e' : x j - y j = (K *ᵥ (L *ᵥ x - L *ᵥ y)) j := by rw [← e]; rfl
  rw [e']
  simp only [mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (by simpa [mulVec, dotProduct] using h k) _

private lemma metaplectic_GL_block (h_fast_growing_2 : theta_modular_transform_under_integer_gaussian_theta_transformations_3) (hS : theta_quasi_periodicity_and_lattice_sum)
    (hM : 0 < M) (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    unitary_equivalence_property M (fromBlocks U 0 0 (U⁻¹)ᵀ) := by
  have hUV : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  have hdet' : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det = ((U⁻¹).det : ℂ) := by
    rw [← Matrix.det_transpose (U⁻¹)]
    exact ((Int.castRingHom ℂ).map_det _).symm
  have det_bound_divisibility : ‖(((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det‖ = 1 := by
    rw [hdet']
    rcases Int.isUnit_iff.mp (Matrix.isUnit_nonsing_inv_det U hU) with h | h <;> simp [h]
  obtain ⟨w, hw, hw1⟩ := unit_norm_complex_square_root _ det_bound_divisibility
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw1
  have hden : ∀ τ : Matrix (Fin g) (Fin g) ℂ, lower_block_linear_action (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      ((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ) := by
    intro τ
    simp [lower_block_linear_action]
  have cont_diff_inv_norm : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ))⁻¹ = (U.map (Int.cast : ℤ → ℂ))ᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [← Matrix.transpose_map, ← int_matrix_map_mul_matrix_quadratic_forms_2, ← Matrix.transpose_mul, hVU,
      Matrix.transpose_one, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have hact : ∀ τ : Matrix (Fin g) (Fin g) ℂ, fractional_linear_transformation (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      U.map (Int.cast : ℤ → ℂ) * τ * (U.map (Int.cast : ℤ → ℂ))ᵀ := by
    intro τ
    rw [fractional_linear_transformation, hden, cont_diff_inv_norm]
    simp [upper_block_linear_action]
  have h_inv_map_cast : (U.map (Int.cast : ℤ → ℝ))⁻¹ = (U⁻¹).map (Int.cast : ℤ → ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [← int_matrix_map_mul_matrix_quadratic_forms_2, hUV, Matrix.map_one _ Int.cast_zero Int.cast_one]
  refine metaplectic_property_from_data hS hM _ (fun c => Uᵀ *ᵥ fun j => ((c.1 j : ℕ) : ℤ))
    (fun c => U⁻¹ *ᵥ fun j => ((c.2 j : ℕ) : ℤ)) (fun c c' h1 h2 => ?_) (fun _ => w⁻¹)
    (fun _ => by rw [norm_inv, hw1, inv_one])
    (fun τ hτ => ⟨w, by rw [hw, hden], fun c => ?_⟩)
  · refine Prod.ext (fin_vec_eq_mod_M (left_inverse_mod_cancel Uᵀ (U⁻¹)ᵀ ?_ _ _ h1))
      (fin_vec_eq_mod_M (left_inverse_mod_cancel U⁻¹ U hUV _ _ h2))
    rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
  · have e1 : ∀ a : Fin g → Fin M, (fun j => ((a j : ℕ) : ℝ) / M) =
        fun j => ((((a j : ℕ) : ℤ)) : ℝ) / M := by
      intro a
      funext j
      simp
    rw [hact, (hS g).2.2, h_fast_growing_2 g τ hτ U hU, h_inv_map_cast, ← Matrix.transpose_map, e1, e1,
      mat_vec_div_compat, mat_vec_div_compat, mul_inv_cancel₀ hw0, one_mul]

public theorem theta_modular_implication_chain_2 : main_theorem_implication_chain_2_gaussian_theta_transformations := by
  intro hInv h_symplectic_invariance h_fast_growing_2 hS symplectic_faithful h_intro_assumption_3 g M hM2 hM γ hγ
  suffices key : ∀ x : symplecticGroup (Fin g) ℤ, unitary_equivalence_property M x.1 from key ⟨γ, hγ⟩
  intro x
  have hx := (Subgroup.eq_top_iff' _).mp (symplectic_faithful g) x
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | ⟨B, hB, hy⟩ | ⟨U, hU, hy⟩
    · rw [hy]
      exact metaplectic_J hInv hS hM
    · rw [hy]
      exact metaplectic_upper_triangular h_symplectic_invariance hS hM2 hM B hB
    · rw [hy]
      exact metaplectic_GL_block h_fast_growing_2 hS hM U hU
  | one => exact metaplectic_identity
  | mul y z _ _ hy hz => exact metaplectic_mul h_intro_assumption_3 y.2 z.2 hy hz
  | inv y _ hy =>
    have h_eval_pair : (y : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) *
        ((y⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1 := by
      rw [← MulMemClass.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
    exact metaplectic_inv h_intro_assumption_3 y.2 (y⁻¹).2 h_eval_pair hy

end bounded_height_framework_2.gaussian_theta_transformations
