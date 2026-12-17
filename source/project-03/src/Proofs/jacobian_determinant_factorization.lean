module
public import Proofs.symplectic_theta_conjecture

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex Filter Topology

section Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def jacobian_matrix_of_family (F : Option ι → (ι → ℂ) → ℂ) :
    Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun s t => t.elim (F s 0) fun p =>
    fderiv ℂ (F s) 0 (Pi.single p 1) / (2 * Real.pi * I)

private def jacobian_matrix_of_map (Φ : (ι → ℂ) → ι → ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun q p => q.elim (p.elim 1 fun _ => 0) fun q =>
    p.elim 0 fun p => fderiv ℂ Φ 0 (Pi.single p 1) q

private def scalar_jacobian_matrix (S : (ι → ℂ) → ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun q p => q.elim (p.elim (S 0) fun p => fderiv ℂ S 0 (Pi.single p 1) /
    (2 * Real.pi * I)) fun q => p.elim 0 fun p => if q = p then S 0 else 0

private lemma expand_as_basis_sum (v : ι → ℂ) : v = ∑ q, v q • (Pi.single q 1 : ι → ℂ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma chain_rule_jacobian_product {G : Option ι → (ι → ℂ) → ℂ} {Φ : (ι → ℂ) → ι → ℂ}
    (phi_zero : Φ 0 = 0) (hΦ : DifferentiableAt ℂ Φ 0) (hG : ∀ s, DifferentiableAt ℂ (G s) 0) :
    jacobian_matrix_of_family G * jacobian_matrix_of_map Φ = jacobian_matrix_of_family fun s => G s ∘ Φ := by
  ext s t
  cases t with
  | none => simp [jacobian_matrix_of_family, jacobian_matrix_of_map, Matrix.mul_apply, Fintype.sum_option, phi_zero]
  | some p =>
    have h_diff_at_zero_2 : DifferentiableAt ℂ (G s) (Φ 0) := by rw [phi_zero]; exact hG s
    simp only [jacobian_matrix_of_family, jacobian_matrix_of_map, Matrix.mul_apply, Fintype.sum_option,
      Matrix.of_apply, Option.elim_none, Option.elim_some, mul_zero, zero_add,
      fderiv_comp 0 h_diff_at_zero_2 hΦ, ContinuousLinearMap.comp_apply, phi_zero]
    conv_rhs => rw [expand_as_basis_sum (fderiv ℂ Φ 0 (Pi.single p 1))]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, smul_eq_mul]
    ring

private lemma factorized_jacobian_product {F : Option ι → (ι → ℂ) → ℂ} {S : (ι → ℂ) → ℂ}
    (κ : Option ι → ℂ) (hF : ∀ s, DifferentiableAt ℂ (F s) 0) (hS : DifferentiableAt ℂ S 0) :
    jacobian_matrix_of_family (fun s t => S t * κ s * F s t) =
      diagonal κ * (jacobian_matrix_of_family F * scalar_jacobian_matrix S) := by
  ext s t
  rw [diagonal_mul]
  cases t with
  | none =>
    simp [jacobian_matrix_of_family, scalar_jacobian_matrix, Matrix.mul_apply, Fintype.sum_option]
    ring
  | some p =>
    have hd : HasFDerivAt (fun t => S t * κ s * F s t)
        ((S 0 * κ s) • fderiv ℂ (F s) 0 + F s 0 • κ s • fderiv ℂ S 0) 0 :=
      (hS.hasFDerivAt.mul_const (κ s)).mul (hF s).hasFDerivAt
    simp only [jacobian_matrix_of_family, scalar_jacobian_matrix, Matrix.mul_apply, Fintype.sum_option,
      Matrix.of_apply, Option.elim_none, Option.elim_some, hd.fderiv,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

private lemma scalar_matrix_determinant (S : (ι → ℂ) → ℂ) :
    (scalar_jacobian_matrix S).det = S 0 ^ Fintype.card ι * S 0 := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ι)]
  have h_reindex_equiv : reindex (Equiv.optionEquivSumPUnit.{0} ι) (Equiv.optionEquivSumPUnit.{0} ι)
      (scalar_jacobian_matrix S) = fromBlocks (diagonal fun _ => S 0) 0
        (Matrix.of fun (_ : Unit) p => fderiv ℂ S 0 (Pi.single p 1) / (2 * Real.pi * I))
        (Matrix.of fun (_ : Unit) (_ : Unit) => S 0) := by
    ext (i | i) (j | j) <;> simp [scalar_jacobian_matrix, diagonal_apply]
  rw [h_reindex_equiv, det_fromBlocks_zero₁₂, det_diagonal, det_unique]
  simp

private lemma determinant_factorization_under_local_equality {F G : Option ι → (ι → ℂ) → ℂ}
    {Φ : (ι → ℂ) → ι → ℂ} {S : (ι → ℂ) → ℂ} (κ : Option ι → ℂ) (phi_zero : Φ 0 = 0)
    (hΦ : DifferentiableAt ℂ Φ 0) (hG : ∀ s, DifferentiableAt ℂ (G s) 0)
    (hF : ∀ s, DifferentiableAt ℂ (F s) 0) (hS : DifferentiableAt ℂ S 0)
    (heq : ∀ s, (fun t => G s (Φ t)) =ᶠ[𝓝 0] fun t => S t * κ s * F s t) :
    (jacobian_matrix_of_family G).det * (jacobian_matrix_of_map Φ).det =
      (∏ s, κ s) * (jacobian_matrix_of_family F).det * (S 0 ^ Fintype.card ι * S 0) := by
  have jacobian_eq : jacobian_matrix_of_family (fun s => G s ∘ Φ) =
      jacobian_matrix_of_family (fun s t => S t * κ s * F s t) := by
    ext s t
    cases t with
    | none => simp [jacobian_matrix_of_family, (heq s).eq_of_nhds]
    | some p =>
      have := (heq s).fderiv_eq (𝕜 := ℂ)
      simp only [jacobian_matrix_of_family, Matrix.of_apply, Option.elim_some]
      rw [show (G s ∘ Φ) = fun t => G s (Φ t) from rfl, this]
  rw [← det_mul, chain_rule_jacobian_product phi_zero hΦ hG, jacobian_eq, factorized_jacobian_product κ hF hS,
    det_mul, det_mul, det_diagonal, scalar_matrix_determinant, mul_assoc]

end Algebra

variable {g : ℕ}

private lemma shift_zero_eq_identity (τ : Matrix (Fin g) (Fin g) ℂ) : tau_deformation_by_basis τ 0 = τ := by
  simp [tau_deformation_by_basis]

private lemma linear_path_directional (σ : Matrix (Fin g) (Fin g) ℂ) (p : upper_triangle_indices g)
    (t : ℂ) : tau_deformation_by_basis σ (t • Pi.single p 1) = σ + t • symmetric_single_entry_matrix p := by
  simp [tau_deformation_by_basis, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

private lemma eisenstein_series_derivative_formula {M : ℕ} {σ : Matrix (Fin g) (Fin g) ℂ}
    {c : derivation_rank_kernel_structure g M} (p : upper_triangle_indices g)
    (hd : DifferentiableAt ℂ (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis σ t) c) 0) :
    theta_derivative_in_modular_direction M σ c p = fderiv ℂ (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis σ t) c) 0
      (Pi.single p 1) / (2 * Real.pi * I) := by
  unfold theta_derivative_in_modular_direction
  have h_sum_elim_eq : (fun t : ℂ => theta_series_zero_linear_term M (σ + t • symmetric_single_entry_matrix p) c) =
      (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis σ t) c) ∘
        fun t : ℂ => t • (Pi.single p 1 : upper_triangle_indices g → ℂ) := by
    funext t
    simp [linear_path_directional]
  have has_deriv_at_smul_single : HasDerivAt (fun t : ℂ => t • (Pi.single p 1 : upper_triangle_indices g → ℂ))
      (Pi.single p 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p 1 : upper_triangle_indices g → ℂ)
  rw [h_sum_elim_eq, (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) has_deriv_at_smul_single (by simp)).deriv]

private lemma frame_determinant_via_jacobian {M : ℕ} (σ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M)
    (hd : ∀ s, DifferentiableAt ℂ (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis σ t) (f s)) 0) :
    extended_frame_determinant M σ f =
      (jacobian_matrix_of_family fun s t => theta_series_zero_linear_term M (tau_deformation_by_basis σ t) (f s)).det := by
  unfold extended_frame_determinant
  congr 1
  ext s t
  cases t with
  | none => simp [jacobian_matrix_of_family, shift_zero_eq_identity]
  | some p => simp [jacobian_matrix_of_family, eisenstein_series_derivative_formula p (hd s)]


private def symmetric_weight_vector (X : Matrix (Fin g) (Fin g) ℂ) : upper_triangle_indices g → ℂ :=
  fun p => if p.1.1 = p.1.2 then X p.1.1 p.1.2 / 2 else X p.1.1 p.1.2

private lemma symmetric_pair_indicator (p : upper_triangle_indices g) (i j : Fin g) :
    symmetric_single_entry_matrix p i j =
      (if p.1.1 = i ∧ p.1.2 = j then 1 else 0) + (if p.1.2 = i ∧ p.1.1 = j then 1 else 0) := by
  simp [symmetric_single_entry_matrix, Matrix.single_apply]

private lemma linear_path_symmetric_offset (σ X : Matrix (Fin g) (Fin g) ℂ) (hX : X.IsSymm) :
    tau_deformation_by_basis σ (symmetric_weight_vector X) = σ + X := by
  ext i j
  simp only [tau_deformation_by_basis, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    symmetric_pair_indicator, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  congr 1
  have hsub : ∀ p q : upper_triangle_indices g, p.1.1 = q.1.1 → p.1.2 = q.1.2 → p = q :=
    fun p q h1 h2 => Subtype.ext (Prod.ext h1 h2)
  rcases lt_trichotomy i j with h | rfl | h
  · have h0 : ∀ p : upper_triangle_indices g, (if p.1.2 = i ∧ p.1.1 = j then symmetric_weight_vector X p else 0) = 0 := by
      intro p
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      have hp := p.2
      rw [h1, h2] at hp
      exact absurd hp (not_le.2 h)
    rw [Finset.sum_eq_single ⟨(i, j), h.le⟩, Finset.sum_eq_zero fun p _ => h0 p]
    · simp [symmetric_weight_vector, h.ne]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, j), h.le⟩ h1 h2) hp
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩, Finset.sum_eq_single (f := fun p : upper_triangle_indices g =>
      if p.1.2 = i ∧ p.1.1 = i then symmetric_weight_vector X p else 0) ⟨(i, i), le_rfl⟩]
    · simp [symmetric_weight_vector]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, i), le_rfl⟩ h2 h1) hp
    · simp
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, i), le_rfl⟩ h1 h2) hp
    · simp
  · have h0 : ∀ p : upper_triangle_indices g, (if p.1.1 = i ∧ p.1.2 = j then symmetric_weight_vector X p else 0) = 0 := by
      intro p
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      have hp := p.2
      rw [h1, h2] at hp
      exact absurd hp (not_le.2 h)
    rw [Finset.sum_eq_zero fun p _ => h0 p, Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [symmetric_weight_vector, h.ne, hX.apply i j]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(j, i), h.le⟩ h2 h1) hp
    · simp

section Entries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}

private lemma matrix_product_differentiable_gaussian_theta_transformations {P Q : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x)
    (hQ : ∀ i j, DifferentiableAt ℂ (fun t => Q t i j) x) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => (P t * Q t) i j) x := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hP i k).mul (hQ k j)

private lemma matrix_det_differentiable_gaussian_theta_transformations {P : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x) :
    DifferentiableAt ℂ (fun t => (P t).det) x := by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ =>
    (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i t => P t (σ i) i)
      fun i _ => (hP (σ i) i).hasFDerivAt).differentiableAt.const_mul _

private lemma matrix_inverse_differentiable_gaussian_theta_transformations {P : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x) (h0 : (P x).det ≠ 0) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => (P t)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine ((matrix_det_differentiable_gaussian_theta_transformations hP).inv h0).mul (matrix_det_differentiable_gaussian_theta_transformations fun k l => ?_)
  by_cases hk : k = j
  · simp [Matrix.updateRow_apply, hk]
  · simpa [Matrix.updateRow_apply, hk] using hP k l

private lemma affine_matrix_differentiable_gaussian_theta_transformations {P : E → Matrix (Fin g) (Fin g) ℂ}
    (K L : Matrix (Fin g) (Fin g) ℂ) (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x)
    (i j : Fin g) : DifferentiableAt ℂ (fun t => (K * P t + L) i j) x := by
  simp only [Matrix.add_apply]
  exact (matrix_product_differentiable_gaussian_theta_transformations (P := fun _ => K) (fun _ _ => differentiableAt_const _) hP i
    j).add_const (L i j)

end Entries

private lemma matrix_exponential_entry_differentiability (τ : Matrix (Fin g) (Fin g) ℂ)
    (t₀ : upper_triangle_indices g → ℂ) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => tau_deformation_by_basis τ t i j) t₀ := by
  simp only [tau_deformation_by_basis, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact (differentiableAt_const _).add
    (DifferentiableAt.fun_sum fun p _ => (differentiableAt_apply p t₀).mul_const _)

private lemma mobius_transform_of_deformed_tau_differentiable_at_zero
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (h0 : (lower_block_linear_action γ τ).det ≠ 0) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => fractional_linear_transformation γ (tau_deformation_by_basis τ t) i j) 0 := by
  have hC := matrix_exponential_entry_differentiability τ (0 : upper_triangle_indices g → ℂ)
  unfold fractional_linear_transformation upper_block_linear_action lower_block_linear_action
  refine matrix_product_differentiable_gaussian_theta_transformations (affine_matrix_differentiable_gaussian_theta_transformations _ _ hC)
    (matrix_inverse_differentiable_gaussian_theta_transformations (affine_matrix_differentiable_gaussian_theta_transformations _ _ hC) ?_) i j
  simpa [shift_zero_eq_identity, lower_block_linear_action] using h0

private def periodicity_difference_under_mobius_deformation (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (t : upper_triangle_indices g → ℂ) : upper_triangle_indices g → ℂ :=
  symmetric_weight_vector (fractional_linear_transformation γ (tau_deformation_by_basis τ t) - fractional_linear_transformation γ τ)

private lemma periodicity_difference_vanishes_at_zero (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : periodicity_difference_under_mobius_deformation γ τ 0 = 0 := by
  ext p
  simp [periodicity_difference_under_mobius_deformation, symmetric_weight_vector, shift_zero_eq_identity]

private lemma periodicity_difference_differentiable_at_zero (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (h0 : (lower_block_linear_action γ τ).det ≠ 0) :
    DifferentiableAt ℂ (periodicity_difference_under_mobius_deformation γ τ) 0 := by
  refine differentiableAt_pi.2 fun p => ?_
  have hE := mobius_transform_of_deformed_tau_differentiable_at_zero γ τ h0 p.1.1 p.1.2
  by_cases hp : p.1.1 = p.1.2
  · simp only [periodicity_difference_under_mobius_deformation, symmetric_weight_vector, hp, ↓reduceIte, Matrix.sub_apply] at hE ⊢
    simp only [div_eq_mul_inv]
    exact (hE.sub_const _).mul_const _
  · simp only [periodicity_difference_under_mobius_deformation, symmetric_weight_vector, hp, ↓reduceIte, Matrix.sub_apply]
    exact hE.sub_const _

private lemma theta_series_differentiable_at_zero_under_deformation (hS : theta_local_analyticity) {M : ℕ}
    {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : symmetric_positive_definite_imag σ) (c : derivation_rank_kernel_structure g M) :
    DifferentiableAt ℂ (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis σ t) c) 0 := by
  obtain ⟨ε, hε, -, hd⟩ := hS g M σ hσ
  exact ((hd c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero

theorem main_symplectic_invariance_theorem : symplectic_invariance_of_nonvanishing_frame := by
  intro h_intro_assumption_3 h_theta_transform_5 h_tau_6 g M hM γ hγ τ hτ ⟨f, hf⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨f, by rwa [Subsingleton.elim (fractional_linear_transformation γ τ) τ]⟩
  obtain ⟨π, ζ, hζ, -, hθ⟩ := h_theta_transform_5 g M hM γ hγ
  have m_pos_x : 0 < M := ((f none).1 ⟨0, hg⟩).pos
  have zeta_nonneg : ∀ c, ζ c ≠ 0 := fun c h => by
    have := hζ c
    rw [h, zero_pow (by positivity)] at this
    exact zero_ne_one this
  have h_siegel_exists : ∀ τ', symmetric_positive_definite_imag τ' → ∃ s : ℂ, s ≠ 0 ∧ ∀ c,
      theta_series_zero_linear_term M (fractional_linear_transformation γ τ') (π c) = s * ζ c * theta_series_zero_linear_term M τ' c := by
    intro τ' hτ'
    obtain ⟨s, A, N, hs, -, h⟩ := hθ τ' hτ'
    exact ⟨s, hs, fun c => by simpa [theta_series_zero_linear_term] using h 0 c⟩
  obtain ⟨hden, hden_2, -⟩ := h_intro_assumption_3 g γ hγ τ hτ
  obtain ⟨ε, hε, h_epsilon_2, -⟩ := h_tau_6 g M τ hτ
  set Φ := periodicity_difference_under_mobius_deformation γ τ with mobius_periodicity_diff
  set F : Option (upper_triangle_indices g) → (upper_triangle_indices g → ℂ) → ℂ :=
    fun s t => theta_series_zero_linear_term M (tau_deformation_by_basis τ t) (f s) with h_theta_zero_linear
  set G : Option (upper_triangle_indices g) → (upper_triangle_indices g → ℂ) → ℂ :=
    fun s u => theta_series_zero_linear_term M (tau_deformation_by_basis (fractional_linear_transformation γ τ) u) ((π ∘ f) s) with h_zero
  have hF : ∀ s, DifferentiableAt ℂ (F s) 0 :=
    fun s => theta_series_differentiable_at_zero_under_deformation h_tau_6 hτ (f s)
  have hG : ∀ s, DifferentiableAt ℂ (G s) 0 :=
    fun s => theta_series_differentiable_at_zero_under_deformation h_tau_6 hden_2 (π (f s))
  have phi_zero : Φ 0 = 0 := periodicity_difference_vanishes_at_zero γ τ
  have hΦ : DifferentiableAt ℂ Φ 0 := periodicity_difference_differentiable_at_zero γ τ hden.ne_zero
  have box_extension_bound : ∀ᶠ t in 𝓝 (0 : upper_triangle_indices g → ℂ), symmetric_positive_definite_imag (tau_deformation_by_basis τ t) :=
    Metric.eventually_nhds_iff.2 ⟨ε, hε, fun t ht => h_epsilon_2 t (by simpa using ht)⟩
  have eventually_near_zero : ∀ᶠ t in 𝓝 (0 : upper_triangle_indices g → ℂ),
      tau_deformation_by_basis (fractional_linear_transformation γ τ) (Φ t) = fractional_linear_transformation γ (tau_deformation_by_basis τ t) := by
    filter_upwards [box_extension_bound] with t ht
    rw [mobius_periodicity_diff, periodicity_difference_under_mobius_deformation, linear_path_symmetric_offset _ _
      (((h_intro_assumption_3 g γ hγ _ ht).2.1.1).sub hden_2.1), add_sub_cancel]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, theta_series_zero_linear_term M τ (f s₀) ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (det_eq_zero_of_column_eq_zero none fun s => by simp [h s])
  have hF0 : F s₀ 0 ≠ 0 := by simpa [h_theta_zero_linear, shift_zero_eq_identity] using hs₀
  have h_eventually_nonzero : ∀ᶠ t in 𝓝 (0 : upper_triangle_indices g → ℂ), F s₀ t ≠ 0 :=
    (hF s₀).continuousAt.eventually_ne hF0
  set S : (upper_triangle_indices g → ℂ) → ℂ := fun t => G s₀ (Φ t) * (ζ (f s₀) * F s₀ t)⁻¹ with h_s_def_3
  have h_diff_at_zero_2 : DifferentiableAt ℂ (G s₀) (Φ 0) := by rw [phi_zero]; exact hG s₀
  have hS : DifferentiableAt ℂ S 0 := by
    show DifferentiableAt ℂ (fun t => G s₀ (Φ t) * (ζ (f s₀) * F s₀ t)⁻¹) 0
    exact (DifferentiableAt.comp (x := 0) h_diff_at_zero_2 hΦ).mul
      (((hF s₀).const_mul _).inv (mul_ne_zero (zeta_nonneg _) hF0))
  have heq : ∀ s, (fun t => G s (Φ t)) =ᶠ[𝓝 0] fun t => S t * ζ (f s) * F s t := by
    intro s
    filter_upwards [box_extension_bound, eventually_near_zero, h_eventually_nonzero] with t ht hc kernel_nonzero
    obtain ⟨σ, -, hσ⟩ := h_siegel_exists _ ht
    simp only [h_zero, h_s_def_3, h_theta_zero_linear, hc, Function.comp_apply, hσ] at kernel_nonzero ⊢
    field_simp [zeta_nonneg (f s₀)]
  have hS0 : S 0 ≠ 0 := by
    obtain ⟨σ, h_sigma_exists_2, hσ⟩ := h_siegel_exists τ hτ
    simp only [h_s_def_3, h_zero, h_theta_zero_linear, phi_zero, shift_zero_eq_identity, Function.comp_apply, hσ] at hF0 ⊢
    simp [h_sigma_exists_2, zeta_nonneg (f s₀), hF0]
  have key := determinant_factorization_under_local_equality (fun s => ζ (f s)) phi_zero hΦ hG hF hS heq
  refine ⟨π ∘ f, fun h => ?_⟩
  rw [frame_determinant_via_jacobian _ _ hG] at h
  rw [← frame_determinant_via_jacobian _ _ hF] at key
  rw [h, zero_mul] at key
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => zeta_nonneg _) hf)
    (mul_ne_zero (pow_ne_zero _ hS0) hS0) key.symm

end bounded_height_framework.gaussian_theta_transformations
