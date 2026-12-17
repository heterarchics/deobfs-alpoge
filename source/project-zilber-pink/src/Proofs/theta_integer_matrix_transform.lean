module
public import Proofs.gaussian_theta_summability_5

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private theorem real_matvec_cast_complex (U : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → ℝ) :
    (fun j => ((U.map ((↑) : ℤ → ℝ) *ᵥ u) j : ℂ)) = U.map ((↑) : ℤ → ℂ) *ᵥ fun j => (u j : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

private theorem integer_matrix_inverse_preserved {U V : Matrix (Fin g) (Fin g) ℤ} (h : U * V = 1) (R : Type*) [Ring R] :
    U.map ((↑) : ℤ → R) * V.map ((↑) : ℤ → R) = 1 := by
  have := congrArg (fun M => M.map (Int.castRingHom R)) h
  simp only [Matrix.map_mul] at this
  simpa using this

private theorem quadratic_form_change_of_basis_gaussian_theta_transformations_2 {U V : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (u : Fin g → ℝ) :
    gaussian_exponential_summand ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) z u =
      gaussian_exponential_summand τ ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) (U.map ((↑) : ℤ → ℝ) *ᵥ u) := by
  have hV := integer_matrix_inverse_preserved hVU ℂ
  simp only [gaussian_exponential_summand, real_matvec_cast_complex]
  set w : Fin g → ℂ := fun j => (u j : ℂ)
  have hq : w ⬝ᵥ ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) *ᵥ w =
      (U.map ((↑) : ℤ → ℂ) *ᵥ w) ⬝ᵥ τ *ᵥ (U.map ((↑) : ℤ → ℂ) *ᵥ w) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hl : w ⬝ᵥ z = (U.map ((↑) : ℤ → ℂ) *ᵥ w) ⬝ᵥ (V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hV, one_mulVec]
  rw [hq, hl]

private def transpose_mul_equiv {U V : Matrix (Fin g) (Fin g) ℤ} (hUV : U * V = 1) (hVU : V * U = 1) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := U *ᵥ n
  invFun m := V *ᵥ m
  left_inv n := by simp [mulVec_mulVec, hVU]
  right_inv m := by simp [mulVec_mulVec, hUV]

private theorem integer_matrix_mulvec_additive (U : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) (a : Fin g → ℝ) :
    (fun j => ((U *ᵥ n) j : ℝ) + (U.map ((↑) : ℤ → ℝ) *ᵥ a) j) =
      U.map ((↑) : ℤ → ℝ) *ᵥ fun j => (n j : ℝ) + a j := by
  funext j
  simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

theorem quadratic_form_conjugation_invariance {U V : Matrix (Fin g) (Fin g) ℤ} (hUV : U * V = 1) (hVU : V * U = 1)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) (a : Fin g → ℝ) (z : Fin g → ℂ) :
    shifted_lattice_sum 0 ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) a z =
      shifted_lattice_sum 0 τ (U.map ((↑) : ℤ → ℝ) *ᵥ a) ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) := by
  simp only [shifted_lattice_sum]
  conv_rhs => rw [← (transpose_mul_equiv hUV hVU).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [transpose_mul_equiv, Equiv.coe_fn_mk, multiset_product_of_reals, Multiset.map_zero, Multiset.prod_zero, one_mul]
  rw [integer_matrix_mulvec_additive, quadratic_form_change_of_basis_gaussian_theta_transformations_2 hVU]

theorem theta_transform_under_integer_matrix {U V : Matrix (Fin g) (Fin g) ℤ} (hUV : U * V = 1) (hVU : V * U = 1)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) (a : Fin g → ℝ) (z : Fin g → ℂ) (j : Fin g) :
    shifted_lattice_sum {j} ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) a z =
      ∑ k, (V j k : ℂ) * shifted_lattice_sum {k} τ (U.map ((↑) : ℤ → ℝ) *ᵥ a) ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) := by
  have hs : ∀ k ∈ Finset.univ, Summable fun m : Fin g → ℤ => (V j k : ℂ) *
      (multiset_product_of_reals {k} (fun i => m i + (U.map ((↑) : ℤ → ℝ) *ᵥ a) i) *
        gaussian_exponential_summand τ ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) fun i => m i + (U.map ((↑) : ℤ → ℝ) *ᵥ a) i) :=
    fun k _ => ((summable_product_norm_unit_shift {k} hτ _ _).of_norm).mul_left _
  simp only [shifted_lattice_sum]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  conv_rhs => rw [← (transpose_mul_equiv hUV hVU).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [transpose_mul_equiv, Equiv.coe_fn_mk]
  rw [integer_matrix_mulvec_additive, quadratic_form_change_of_basis_gaussian_theta_transformations_2 hVU]
  set u : Fin g → ℝ := fun i => (n i : ℝ) + a i
  have hu : u j = ∑ k, (V j k : ℝ) * (U.map ((↑) : ℤ → ℝ) *ᵥ u) k := by
    have h := congrFun (mulVec_mulVec u (V.map ((↑) : ℤ → ℝ)) (U.map ((↑) : ℤ → ℝ))) j
    rw [integer_matrix_inverse_preserved hVU ℝ, one_mulVec] at h
    rw [← h]
    simp [mulVec, dotProduct]
  simp only [multiset_product_of_reals, Multiset.map_singleton, Multiset.prod_singleton, ← mul_assoc, ← Finset.sum_mul]
  rw [hu]
  push_cast
  rfl

end bounded_height_framework.gaussian_theta_transformations
