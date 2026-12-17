module

public import Proofs.theta_transformation_law_3
import Proofs.symplectic_block_relations
import Proofs.quadratic_form_bounds_4
import Proofs.gaussian_theta_summability_4

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex height_discriminant_degree_bounds

variable {g : ℕ}

private lemma symmetric_matrix_decomposition_recovers_tau {τ τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (h_tau0_nonneg : τ₀.IsSymm) : tau_deformation_by_basis τ₀ (matrix_to_symmetric_form (τ - τ₀)) = τ := by
  change τ₀ + matrix_from_symmetric_function (matrix_to_symmetric_form (τ - τ₀)) = τ
  rw [symmetric_form_involutive (hτ.sub h_tau0_nonneg)]
  abel

private lemma matrix_to_symmetric_form_is_continuous : Continuous (matrix_to_symmetric_form (g := g)) := by
  refine continuous_pi fun p => ?_
  unfold matrix_to_symmetric_form
  split_ifs <;> fun_prop

private theorem theta_function_continuous_on_positive_definite_locus (M : ℕ) (c : derivation_rank_kernel_structure g M) :
    ContinuousOn (fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => theta_series_with_shift_gaussian_theta_transformations_3 M x.1 x.2 c)
      {x | symmetric_positive_definite_complex_matrix x.1} := by
  intro x₀ hx₀
  have hx0_ne_zero : symmetric_positive_definite_complex_matrix x₀.1 := hx₀
  obtain ⟨ε, hε, -, hsmooth⟩ := main_theorem_gaussian_theta_transformations_7 g M x₀.1 hx0_ne_zero
  let φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (upper_triangle_indices g → ℂ) × (Fin g → ℂ) :=
    fun x => (matrix_to_symmetric_form (x.1 - x₀.1), x.2)
  have hφ : Continuous φ :=
    (matrix_to_symmetric_form_is_continuous.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd
  have h0 : matrix_to_symmetric_form (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
    funext p
    simp [matrix_to_symmetric_form]
  have hmem : φ x₀ ∈ Metric.ball (0 : upper_triangle_indices g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) := by
    refine ⟨?_, Set.mem_univ _⟩
    simpa [φ, h0] using hε
  have hG := ((hsmooth c).continuousOn.continuousAt
    ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds hmem)).comp hφ.continuousAt
  refine hG.continuousWithinAt.congr (fun x hx => ?_) ?_
  · have hx' : symmetric_positive_definite_complex_matrix x.1 := hx
    simp only [Function.comp_apply, φ, symmetric_matrix_decomposition_recovers_tau hx'.1 hx0_ne_zero.1]
  · simp only [Function.comp_apply, φ, symmetric_matrix_decomposition_recovers_tau hx0_ne_zero.1 hx0_ne_zero.1]

private lemma inverse_symplectic_jacobian_continuous_at_positive_definite {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_tau0_nonneg : symmetric_positive_definite_complex_matrix τ₀) :
    ContinuousAt (fun τ => (lower_block_linear_action γ τ)⁻¹) τ₀ := by
  have hu := (symplectic_action_well_definedness_instance g γ hγ τ₀ h_tau0_nonneg).1
  have hd : Continuous (lower_block_linear_action γ) := by
    unfold lower_block_linear_action
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  refine (continuousAt_matrix_inv _ ?_).comp hd.continuousAt
  simpa using NormedRing.inverse_continuousAt hu.unit

private lemma inverse_transpose_jacobian_continuous_at_symplectic
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_tau0_nonneg : symmetric_positive_definite_complex_matrix τ₀) :
    ContinuousAt (fun τ => (lower_block_linear_action γ τ)⁻¹ᵀ) τ₀ :=
  continuous_id.matrix_transpose.continuousAt.comp (inverse_symplectic_jacobian_continuous_at_positive_definite hγ h_tau0_nonneg)

private lemma symplectic_action_continuous_at_gaussian_theta_transformations_3 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_tau0_nonneg : symmetric_positive_definite_complex_matrix τ₀) :
    ContinuousAt (numerator_block γ) τ₀ := by
  have hn : Continuous (upper_block_linear_action γ) := by
    unfold upper_block_linear_action
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hm : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × Matrix (Fin g) (Fin g) ℂ => p.1 * p.2 :=
    continuous_fst.matrix_mul continuous_snd
  exact hm.continuousAt.comp (hn.continuousAt.prodMk (inverse_symplectic_jacobian_continuous_at_positive_definite hγ h_tau0_nonneg))

private theorem theta_multiplier_continuity {M : ℕ} (hM : 0 < M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {ε : derivation_rank_kernel_structure g M → ℂ} (hε : ∀ c, ε c ≠ 0) {S : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hS : ∀ τ, symmetric_positive_definite_complex_matrix τ → ∀ z c,
      theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) ((lower_block_linear_action γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (lower_block_linear_action γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) :
    ContinuousOn S {τ | symmetric_positive_definite_complex_matrix τ} := by
  intro τ₀ h_tau0_nonneg
  have h_siegel_height_bound_2 : symmetric_positive_definite_complex_matrix τ₀ := h_tau0_nonneg
  let c₀ : derivation_rank_kernel_structure g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨z₀, hz₀⟩ := nonvanishing_of_period_matrix_gaussian_theta_transformations_3 g M τ₀ h_siegel_height_bound_2 c₀
  have hθ := theta_function_continuous_on_positive_definite_locus M c₀
  have hP := inverse_transpose_jacobian_continuous_at_symplectic hγ h_siegel_height_bound_2
  have hden : ContinuousWithinAt (fun τ => theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c₀) {τ | symmetric_positive_definite_complex_matrix τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => theta_series_with_shift_gaussian_theta_transformations_3 M x.1 x.2 c₀)
      (f := fun τ => (τ, z₀)) (hθ (τ₀, z₀) h_siegel_height_bound_2)
      (continuous_id.prodMk continuous_const).continuousWithinAt (fun τ hτ => hτ)
  have alg_hom_result : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => X *ᵥ z₀ :=
    continuous_id.matrix_mulVec continuous_const
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ContinuousAt (fun τ => (numerator_block γ τ, (lower_block_linear_action γ τ)⁻¹ᵀ *ᵥ z₀))
      τ₀ :=
    (symplectic_action_continuous_at_gaussian_theta_transformations_3 hγ h_siegel_height_bound_2).prodMk (alg_hom_result.continuousAt.comp hP)
  have hnum : ContinuousWithinAt
      (fun τ => theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) ((lower_block_linear_action γ τ)⁻¹ᵀ *ᵥ z₀) c₀)
      {τ | symmetric_positive_definite_complex_matrix τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => theta_series_with_shift_gaussian_theta_transformations_3 M x.1 x.2 c₀)
      (f := fun τ => (numerator_block γ τ, (lower_block_linear_action γ τ)⁻¹ᵀ *ᵥ z₀))
      (hθ _ (symplectic_action_well_definedness_instance g γ hγ τ₀ h_siegel_height_bound_2).2.1) map_commutes_homogeneous_component_linear_forms_and_integrality_conditions.continuousWithinAt
      (fun τ (hτ : symmetric_positive_definite_complex_matrix τ) => (symplectic_action_well_definedness_instance g γ hγ τ hτ).2.1)
  have hq : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => exp (Real.pi * I *
      (z₀ ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * X) *ᵥ z₀)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_const.dotProduct
      ((continuous_const.matrix_mul continuous_id).matrix_mulVec continuous_const)))
  have exp_nilpotent_intertiner := (hq.continuousAt.comp hP).continuousWithinAt (s := {τ | symmetric_positive_definite_complex_matrix τ})
  have kernel_nonzero : ∀ᶠ τ in nhdsWithin τ₀ {τ | symmetric_positive_definite_complex_matrix τ}, theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c₀ ≠ 0 :=
    hden.tendsto.eventually_ne hz₀
  have hR := hnum.div ((exp_nilpotent_intertiner.mul continuousWithinAt_const).mul hden)
    (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)
  refine hR.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [kernel_nonzero, self_mem_nhdsWithin] with τ hτ h_tau_in_s
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ h_tau_in_s z₀ c₀, eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hτ)]
    ring
  · simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ₀ h_siegel_height_bound_2 z₀ c₀,
      eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)]
    ring


theorem theta_transformation_implies_doubling :
    theta_implies_doubling := by
  intro hT g N hN M hM hKM hNM γ hγ hcong
  obtain ⟨ε, hε0, hε, hτ⟩ := hT g N hN M hM hKM hNM γ hγ hcong
  classical
  let S : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if h : symmetric_positive_definite_complex_matrix τ then (hτ τ h).choose else 0
  have hS : ∀ τ, symmetric_positive_definite_complex_matrix τ → S τ ≠ 0 ∧ ∀ z c,
      theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) ((lower_block_linear_action γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (lower_block_linear_action γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c := by
    intro τ h
    simp only [S, h, ↓reduceDIte]
    exact (hτ τ h).choose_spec
  have hSc := theta_multiplier_continuity hM hγ hε0 (fun τ h => (hS τ h).2)
  have hq : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      exp (Real.pi * I * (p.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * p.1) *ᵥ p.2)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_snd.dotProduct
      ((continuous_const.matrix_mul continuous_fst).matrix_mulVec continuous_snd)))
  refine ⟨ε, fun τ => (lower_block_linear_action γ τ)⁻¹ᵀ,
    fun x => S x.1 * exp (Real.pi * I * (x.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
      (lower_block_linear_action γ x.1)⁻¹ᵀ) *ᵥ x.2)),
    hε, fun τ h => (inverse_transpose_jacobian_continuous_at_symplectic hγ h).continuousWithinAt,
    fun x hx => ?_, fun τ hτ' z => ⟨mul_ne_zero (hS τ hτ').1 (Complex.exp_ne_zero _), fun c => ?_⟩⟩
  · have hE := hq.continuousAt.comp
      (((inverse_transpose_jacobian_continuous_at_symplectic hγ hx).comp continuousAt_fst).prodMk
        continuousAt_snd)
    exact ((hSc x.1 hx).comp continuousWithinAt_fst (fun y hy => hy)).mul hE.continuousWithinAt
  · exact (hS τ hτ').2 z c

end bounded_height_framework_2.gaussian_theta_transformations
