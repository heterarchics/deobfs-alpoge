module
public import Proofs.homogeneous_ideal_decomposition

public section

noncomputable section

namespace bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

open MvPolynomial

theorem subst_matrix_row_as_linear_form {K : Type} [Field K] {n : ℕ} (G H : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    subst H (∑ j, C (G i j) * X j) = ∑ k, C ((G * H) i k) * X k := by
  simp only [subst, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

theorem subst_matrix_product_composition {K : Type} [Field K] {n : ℕ} (G H : Matrix (Fin n) (Fin n) K) (q : MvPolynomial (Fin n) K) :
    subst (G * H) q = subst H (subst G q) := by
  change _ = (aeval fun i => ∑ j, C (H i j) * X j) (aeval (fun i => ∑ j, C (G i j) * X j) q)
  rw [← AlgHom.comp_apply, comp_aeval]
  exact congrArg (fun f => aeval f q) (funext fun i => (subst_matrix_row_as_linear_form G H i).symm)

theorem linear_map_multiplicative_composition_2 : linear_map_multiplicative_composition := by
  intro K _ n N G H
  refine LinearMap.ext fun q => Subtype.ext ?_
  exact subst_matrix_product_composition G H q

end bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition
