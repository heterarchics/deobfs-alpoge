module
public import Proofs.galois_matrix_unramified_prime

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.padic_norm_det

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem det_smul_one_eq_norm_pow (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) :
    (basis_matrix_lift ω (a • (1 : Matrix κ κ O))).det = Algebra.norm ℤ a ^ Fintype.card κ := by
  have h : basis_matrix_lift ω (a • (1 : Matrix κ κ O)) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix κ κ ℤ) (Algebra.leftMulMatrix ω a) := by
    ext ⟨k, d⟩ ⟨i, c⟩
    rw [Matrix.kroneckerMap_apply, Algebra.leftMulMatrix_eq_repr_mul]
    by_cases hki : k = i
    · subst hki
      simp [basis_matrix_lift]
    · simp [basis_matrix_lift, hki]
  rw [h, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Algebra.norm_eq_matrix_det ω]

end additive_combinatorics_sieve.Field.padic_norm_det
