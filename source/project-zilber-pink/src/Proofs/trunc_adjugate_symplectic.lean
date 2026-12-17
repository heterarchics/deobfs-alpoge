module
public import Proofs.matroid_field_bridge

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

theorem map_trunc_adjugate_identity {O K : Type} [CommRing O] [Field K] (φ : O →+* K) {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) (q e : ℕ) :
    matrix_step_filtration_foundations.trunc_times_inverse (g.map φ) q e = (matrix_step_filtration_foundations.trunc O q e * matrix_step_filtration_foundations.left_J_negation g.adjugate e).map φ := by
  have hinv : (matrix_step_filtration_foundations.left_J_negation (g.map φ) e)⁻¹ = (matrix_step_filtration_foundations.left_J_negation g.adjugate e).map φ := by
    apply Matrix.inv_eq_right_inv
    rw [← matrix_step_filtration_foundations.matrix_fn_commutes_with_map, ← Matrix.map_mul, ← matrix_step_filtration_foundations.mul_anti, Matrix.adjugate_mul, hg, one_smul,
      matrix_step_filtration_foundations.matrix_fn_identity, Matrix.map_one φ φ.map_zero φ.map_one]
  unfold matrix_step_filtration_foundations.trunc_times_inverse
  rw [hinv, Matrix.map_mul]
  congr 1
  ext i j
  simp [matrix_step_filtration_foundations.trunc, apply_ite φ]

theorem toF_trunc_adjugate_identity {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) (q e : ℕ) :
    matrix_step_filtration_foundations.trunc_times_inverse (toF (𝔽 := 𝔽) g) q e = toF (matrix_step_filtration_foundations.trunc O q e * matrix_step_filtration_foundations.left_J_negation g.adjugate e) := map_trunc_adjugate_identity (algebraMap O 𝔽) hg q e

theorem unipotent_upper_map_eq {O K : Type} [CommRing O] [Field K] (φ : O →+* K) (u : O) :
    (!![1, -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map φ = matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations ((φ u : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations, OnePoint.elim_some]

theorem infinity_maps_to_symplectic_matrix {K : Type} [Field K] :
    matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint K) = (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations, OnePoint.elim_infty]

end additive_combinatorics_sieve.Field
