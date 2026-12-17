module
public import Proofs.homogeneous_ideal_decomposition

public section

namespace bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

open Matrix MvPolynomial

theorem det_power_mul (hMul : linear_map_multiplicative_composition) {K : Type} [Field K] {n N : ℕ} (A B : Matrix (Fin n) (Fin n) K)
    (hA : LinearMap.det (subst_linear_map A N) ^ n =
      A.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N)))
    (hB : LinearMap.det (subst_linear_map B N) ^ n =
      B.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N))) :
    LinearMap.det (subst_linear_map (A * B) N) ^ n =
      (A * B).det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N)) := by
  rw [hMul K n N A B, LinearMap.det_comp, mul_pow, hA, hB, Matrix.det_mul, mul_pow, mul_comm]

theorem determinant_formula_from_ingredients_sigma_ideal_homogeneous_decomposition_2 : determinant_formula_from_ingredients_sigma_ideal_homogeneous_decomposition_3 := by
  intro hMul h_witness_53 h_theta_transform_2 K _ _ n N G
  induction G using Matrix.diagonal_transvection_induction with
  | hdiag d _ => rw [h_witness_53 K n N d, Matrix.det_diagonal]
  | htransvec t =>
    rw [TransvectionStruct.det, one_pow]
    cases t with
    | mk i j hij c => rw [TransvectionStruct.toMatrix_mk, h_theta_transform_2 K n N i j c hij, one_pow]
  | hmul A B hA hB => exact det_power_mul hMul A B hA hB

end bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition
