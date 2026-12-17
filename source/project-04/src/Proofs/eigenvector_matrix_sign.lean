module
public import Proofs.weierstrass_galois_data
import Proofs.modular_construction_holds
import Proofs.discriminant_nonzero

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem eigenvector_matrix_is_pm_identity {T : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ v, T.mulVec v = v ∨ T.mulVec v = -v) : T = 1 ∨ T = -1 := by
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : T 1 0 = 0 := by
    rcases h ![1, 0] with h0 | h0 <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 1
  have h_upper_unipotent_apply : T 0 1 = 0 := by
    rcases h ![0, 1] with h1 | h1 <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 0
  rcases h ![1, 1] with h2 | h2
  · left
    have a := congrFun h2 0
    have b := congrFun h2 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_upper_unipotent_apply] at a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_upper_unipotent_apply]
  · right
    have a := congrFun h2 0
    have b := congrFun h2 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_upper_unipotent_apply] at a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_upper_unipotent_apply]

theorem theta_transform_condition.transported_matrix_unique_up_to_sign {σ : ℂ ≃+* ℂ} {τ₁ τ₂ : ℍ} {S S' : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hj : modular_j_invariant_ratio τ₂ ≠ 0 ∧ modular_j_invariant_ratio τ₂ ≠ 1728) (hS : theta_transform_condition σ τ₁ τ₂ S)
    (hS' : theta_transform_condition σ τ₁ τ₂ S') (hd : S.det ≠ 0) (hd' : S'.det ≠ 0) : S' = S ∨ S' = -S := by
  have hΔ : discriminant_j_invariant τ₂ ≠ 0 := discriminant_nonzero_valuation_height_bounds_5_2 weierstrass_p_main_result τ₂
  have left_kernel_of_one_minus_eps : j_invariant_ratio τ₂ = modular_j_invariant_ratio τ₂ := j_invariant_six_properties_conjunction.2.2.2.1 τ₂
  have hc₄ : eisenstein_g2_scaled τ₂ ≠ 0 := by
    intro h
    apply hj.1
    rw [← left_kernel_of_one_minus_eps, j_invariant_ratio, h]
    simp
  have c6_ne_zero_2 : eisenstein_g3_scaled τ₂ ≠ 0 := by
    intro h
    apply hj.2
    rw [← left_kernel_of_one_minus_eps, j_invariant_ratio, div_eq_iff hΔ, discriminant_j_invariant, h]
    ring
  have hx : ∀ v, weierstrass_p_at_lattice_point p (S'.mulVec v) τ₂ = weierstrass_p_at_lattice_point p (S.mulVec v) τ₂ := by
    intro v
    have h := (hS' 0 v).symm.trans (hS 0 v)
    simp only [scaled_weierstrass_triple] at h
    rw [div_left_inj' hΔ] at h
    exact mul_left_cancel₀ (mul_ne_zero hc₄ c6_ne_zero_2) h
  have pm_intertwining_2 : ∀ v, S'.mulVec v = S.mulVec v ∨ S'.mulVec v = -S.mulVec v := by
    intro v
    by_cases fatou_component : v = 0
    · subst fatou_component
      simp
    have ha : S'.mulVec v ≠ 0 := fun h => fatou_component (Matrix.eq_zero_of_mulVec_eq_zero hd' h)
    have hb : S.mulVec v ≠ 0 := fun h => fatou_component (Matrix.eq_zero_of_mulVec_eq_zero hd h)
    by_contra hc
    rw [not_or] at hc
    exact (seven_theta_modular_properties_conjunction.2.2.2.2.2.1 p _ _ ha hb hc.1 hc.2).1 τ₂ (hx v)
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hd
  have hT : ∀ v, (S⁻¹ * S').mulVec v = v ∨ (S⁻¹ * S').mulVec v = -v := by
    intro v
    rw [← Matrix.mulVec_mulVec]
    rcases pm_intertwining_2 v with h | h
    · left
      rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hu, Matrix.one_mulVec]
    · right
      rw [h, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hu, Matrix.one_mulVec]
  have s_eq_product : S' = S * (S⁻¹ * S') := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hu, Matrix.one_mul]
  rcases eigenvector_matrix_is_pm_identity hT with h | h
  · left
    rw [s_eq_product, h, Matrix.mul_one]
  · right
    rw [s_eq_product, h, Matrix.mul_neg, Matrix.mul_one]

end valuation_height_bounds_4.entropy_structure
