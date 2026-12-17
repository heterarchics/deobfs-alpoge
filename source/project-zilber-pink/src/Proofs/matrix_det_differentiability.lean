import Mathlib
import Proofs.bounded_homogeneous_matrix_bounds

set_option autoImplicit false
noncomputable section
open Matrix Complex

namespace matrix_quadratic_form_bounds.matrix_differentiability
variable {g : ℕ}

private theorem det_differentiable_at_matrix_differentiability {n : Type} [Fintype n] [DecidableEq n] {f : ℂ → Matrix n n ℂ} {z : ℂ}
    (hf : ∀ i j, DifferentiableAt ℂ (fun w => f w i j) z) :
    DifferentiableAt ℂ (fun w => (f w).det) z := by
  simp only [Matrix.det_apply']
  fun_prop

private theorem matrix_inverse_differentiable_at {n : Type} [Fintype n] [DecidableEq n] {f : ℂ → Matrix n n ℂ} {z : ℂ}
    (hf : ∀ i j, DifferentiableAt ℂ (fun w => f w i j) z) (hz : (f z).det ≠ 0) (i j : n) :
    DifferentiableAt ℂ (fun w => (f w)⁻¹ i j) z := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (DifferentiableAt.inv (det_differentiable_at_matrix_differentiability hf) hz).mul (det_differentiable_at_matrix_differentiability fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact hf a b

private theorem den_matrix_entry_differentiable (γ : matrix_over g ℤ) (σ S : triplet_structure g) (z : ℂ) (i j : Fin g) :
    DifferentiableAt ℂ (fun w : ℂ => den γ (σ + w • S) i j) z := by
  simp only [den, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem den_determinant_differentiable (γ : matrix_over g ℤ) (σ S : triplet_structure g) (z : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => (den γ (σ + w • S)).det) z :=
  det_differentiable_at_matrix_differentiability (den_matrix_entry_differentiable γ σ S z)

private theorem inverse_den_differentiable_at (γ : matrix_over g ℤ) (σ S : triplet_structure g) {z : ℂ} (hz : (den γ (σ + z • S)).det ≠ 0)
    (i j : Fin g) : DifferentiableAt ℂ (fun w : ℂ => multiplicative_action_instance γ (σ + w • S) i j) z := by
  have hinv := matrix_inverse_differentiable_at (den_matrix_entry_differentiable γ σ S z) hz
  simp only [multiplicative_action_instance, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.mul ?_ (hinv k j)
  fun_prop

theorem composition_with_inverse_differentiable (hL2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) (σ S : triplet_structure g) {u : triplet_structure g → ℂ}
    (hu : differentiable_on_matrix_subset u) {z : ℂ} (hz : ∀ᶠ w in nhds z, σ + w • S ∈ symm_implies g) :
    DifferentiableAt ℂ (fun w : ℂ => u (multiplicative_action_instance γ.1 (σ + w • S))) z := by
  obtain ⟨hact, exists_integer_valued_element_sharing_kernel, -, hQ⟩ := hL2 g
  have hmem : ∀ τ ∈ symm_implies g, multiplicative_action_instance γ.1 τ ∈ symm_implies g := fun τ hτ => by
    rw [hact]; exact ((hQ _ (exists_integer_valued_element_sharing_kernel γ).1).2 τ hτ).1
  have norm_nonneg_z : σ + z • S ∈ symm_implies g := hz.self_of_nhds
  have differentiability_of_matrix_determinant : (den γ.1 (σ + z • S)).det ≠ 0 := ((exists_integer_valued_element_sharing_kernel γ).2 _ norm_nonneg_z).1
  have hh : DifferentiableAt ℂ (fun w : ℂ => fun i j => multiplicative_action_instance γ.1 (σ + w • S) i j) z :=
    differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => inverse_den_differentiable_at γ.1 σ S differentiability_of_matrix_determinant i j
  have hmaps : Set.MapsTo (fun w : ℂ => fun i j => multiplicative_action_instance γ.1 (σ + w • S) i j)
      {w | σ + w • S ∈ symm_implies g} {τ | Matrix.of τ ∈ symm_implies g} := fun w hw => hmem _ hw
  have h_comp_diff := (hu _ (hmaps norm_nonneg_z)).comp z hh.differentiableWithinAt hmaps
  exact h_comp_diff.differentiableAt hz

theorem finite_set_preserves_property {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))} (hB : Base g M c 𝒯)
    (T : Finset (separating_model_data g M)) : differentiable_on_matrix_subset (Z_F_family M T) := by
  intro τ hτ
  show DifferentiableWithinAt ℂ (fun τ => ∏ i ∈ T, rational_theta_series M (Matrix.of τ) i) _ τ
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableWithinAt_const _
  | insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hB.jet_implies a τ hτ).mul ih

theorem product_of_polynomials_is_polynomial {u v : triplet_structure g → ℂ} (hu : differentiable_on_matrix_subset u) (boolean_component_weight : differentiable_on_matrix_subset v) : differentiable_on_matrix_subset (fun τ => u τ * v τ) :=
  fun τ hτ => (hu τ hτ).mul (boolean_component_weight τ hτ)

theorem power_of_polynomial_is_polynomial {u : triplet_structure g → ℂ} (hu : differentiable_on_matrix_subset u) (n : ℕ) : differentiable_on_matrix_subset (fun τ => u τ ^ n) :=
  fun τ hτ => (hu τ hτ).pow n

end matrix_quadratic_form_bounds.matrix_differentiability
