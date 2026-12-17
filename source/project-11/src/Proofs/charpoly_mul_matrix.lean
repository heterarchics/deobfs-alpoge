import Proofs.transcendental_derivation_data

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero bounded_height_framework.D

variable {R : Type} [CommRing R]

def charpoly_of_mul_matrix (g A : R[X][X]) (hg : g.Monic) : R[X][X] :=
  (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A)).charpoly

theorem charpoly_of_mul_matrix_monic (g A : R[X][X]) (hg : g.Monic) : (charpoly_of_mul_matrix g A hg).Monic := by
  exact Matrix.charpoly_monic _

theorem charpoly_of_mul_matrix_degree [Nontrivial R] (g A : R[X][X]) (hg : g.Monic) :
    (charpoly_of_mul_matrix g A hg).natDegree = g.natDegree := by
  rw [charpoly_of_mul_matrix, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rfl

theorem monic_poly_eval_root_transfer {S : Type} [CommRing S] (g A : R[X][X]) (hg : g.Monic)
    (ψ : R →+* S) (t y : S) (hy : g.eval₂ (eval₂RingHom ψ t) y = 0) :
    (charpoly_of_mul_matrix g A hg).eval₂ (eval₂RingHom ψ t) (A.eval₂ (eval₂RingHom ψ t) y) = 0 := by
  set φ : AdjoinRoot g →+* S := AdjoinRoot.lift (eval₂RingHom ψ t) y hy
  have hφ : φ.comp (algebraMap R[X] (AdjoinRoot g)) = eval₂RingHom ψ t :=
    AdjoinRoot.lift_comp_of hy
  have house_zero_eq_zero_house_function_and_theta_polynomials : aeval (AdjoinRoot.mk g A) (charpoly_of_mul_matrix g A hg) = 0 := by
    apply (injective_iff_map_eq_zero
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis)).mp
      (Algebra.leftMulMatrix_injective _)
    rw [← Polynomial.aeval_algHom_apply, charpoly_of_mul_matrix, Matrix.aeval_self_charpoly]
  have h := congrArg φ house_zero_eq_zero_house_function_and_theta_polynomials
  rw [aeval_def, Polynomial.hom_eval₂, hφ, map_zero] at h
  simpa [φ, AdjoinRoot.lift_mk] using h

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
