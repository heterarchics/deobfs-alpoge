import Proofs.adjoint_trace_form
import Proofs.orbit_map_structural_axioms

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix NormedSpace
variable {n : ℕ} {L : structure_alt_jac n} {𝕂 : Type} [RCLike 𝕂]

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸] (δ : 𝔸)
variable (𝕂) in
theorem continuous_exp_smul_delta : Continuous fun t : 𝕂 => exp (t • δ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const δ t).continuousAt
theorem exp_conjugation_ode_solution {φ : 𝕂 → 𝔸} (h : ∀ t, HasDerivAt φ (δ * φ t - φ t * δ) t) : exp (-δ) * φ 1 * exp δ = φ 0 := by
  have d : ∀ t : 𝕂, HasDerivAt (fun t : 𝕂 => exp (t • -δ) * φ t * exp (t • δ)) 0 t := fun t =>
    (((hasDerivAt_exp_smul_const (-δ) t).fun_mul (h t)).fun_mul (hasDerivAt_exp_smul_const' δ t)).congr_deriv
      (by noncomm_ring)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
variable (𝕂) in
include 𝕂 in
theorem exp_neg_delta_mul_exp_delta : exp (-δ) * exp δ = 1 := by
  simpa using exp_conjugation_ode_solution δ (φ := fun _ : 𝕂 => 1) fun t => (hasDerivAt_const t 1).congr_deriv (by simp)
theorem exp_conjugation_linear_map [FiniteDimensional 𝕂 𝔸] (Φ : 𝔸 →ₗ[𝕂] 𝔸) (h : ∀ b, Φ (δ * b) = δ * Φ b - Φ b * δ) :
    exp (-δ) * Φ (exp δ) * exp δ = Φ 1 := by
  simpa using exp_conjugation_ode_solution δ (φ := fun t : 𝕂 => Φ (exp (t • δ))) fun t =>
    (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)).congr_deriv (h _)
end

section
open scoped Matrix.Norms.Operator
variable (δ : Matrix (Fin n) (Fin n) 𝕂)
theorem continuous_exp_smul_delta_alt : Continuous fun t : 𝕂 => exp (t • δ) := continuous_exp_smul_delta 𝕂 δ
theorem exp_delta_mul_exp_neg_delta : exp δ * exp (-δ) = 1 := mul_eq_one_comm.1 (exp_neg_delta_mul_exp_delta 𝕂 δ)
variable {δ} in
theorem exp_ad_delta_is_inner_automorphism (d : ∀ x, ad L 𝕂 (δ *ᵥ x) = δ * ad L 𝕂 x - ad L 𝕂 x * δ) : equivariant_matrix L (exp δ) := fun x => by
  have : exp (-δ) * ad L 𝕂 (exp δ *ᵥ x) * exp δ = ad L 𝕂 ((1 : Matrix (Fin n) (Fin n) 𝕂) *ᵥ x) :=
    exp_conjugation_linear_map (𝕂 := 𝕂) δ ⟨⟨fun M => ad L 𝕂 (M *ᵥ x), fun _ _ => by rw [add_mulVec, ad_add_rational_to_real_matrix_lie_algebra]⟩, fun _ _ => by
      simp only [smul_mulVec, ad_smul_rational_to_real_matrix_lie_algebra, RingHom.id_apply]⟩ fun b => (congrArg _ (mulVec_mulVec x δ b).symm).trans (d _)
  rw [one_mulVec] at this
  rw [← this, ← mul_assoc, ← mul_assoc, exp_delta_mul_exp_neg_delta, one_mul]
end

theorem exp_ad_linear_comb_is_inner_automorphism (Z : Fin n → 𝕂) : equivariant_matrix L (exp (ad L 𝕂 Z)) := exp_ad_delta_is_inner_automorphism (ad_jacobi_identity_simultaneous_diagonalization_lie Z)

theorem exp_ad_preserves_set {J₀ y : Fin n → ℝ} (Z : Fin n → ℝ) (hy : y ∈ affine_set L J₀) : exp (ad L ℝ Z) *ᵥ y ∈ affine_set L J₀ := by
  have c : Continuous fun t : ℝ => exp (t • ad L ℝ Z) *ᵥ y := (continuous_exp_smul_delta_alt _).matrix_mulVec continuous_const
  have := (isPreconnected_range c).subset_connectedComponentIn (x := y) (F := matrix_factorization_consequence L) ⟨0, by simp⟩ (by
    rintro _ ⟨t, rfl⟩
    simp only [← ad_smul_rational_to_real_matrix_lie_algebra]
    exact (exp_ad_linear_comb_is_inner_automorphism _).matrix_factorization_consequence (exp_delta_mul_exp_neg_delta _) (connectedComponentIn_subset _ _ hy))
  rw [affine_set, connectedComponentIn_eq hy]
  exact this ⟨1, by simp⟩

theorem exp_ad_preserves_data_structure (D : flatness_data) (Z : vec_2 D.n ℝ) : N.is_good_transform D (exp (ad D.L ℝ Z)) ∧ ∀ y ∈ D.X, exp (ad D.L ℝ Z) *ᵥ y ∈ D.X :=
  ⟨⟨isUnit_det_of_right_inverse (exp_delta_mul_exp_neg_delta _), exp_ad_linear_comb_is_inner_automorphism Z⟩, fun _ => exp_ad_preserves_set Z⟩

end almost_complex_lattice_automorphic.L
