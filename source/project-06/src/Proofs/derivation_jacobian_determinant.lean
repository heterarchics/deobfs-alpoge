module
public import Proofs.wronskian_valuation_extension

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.relation_1_preserves_property
open bounded_height_framework.distance_completeness

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

private theorem linear_combination_derivations_apply_derivation_determinant_approximation (c : Fin n → K) (e : Fin n → Derivation ℚ K K) (x : K) :
    (∑ j, c j • e j) x = ∑ j, c j * e j x := by
  change ((∑ j, c j • e j : Derivation ℚ K K) : K →ₗ[ℚ] K) x = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

theorem derivation_expansion_in_dual_basis_derivation_determinant_approximation_2 {τ : Fin n → K} {shift_deriv : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (homogeneous_poly_deriv_at_zero : ∀ a b, shift_deriv b (τ a) = if a = b then 1 else 0) (D : Derivation ℚ K K) :
    D = ∑ j, D (τ j) • shift_deriv j := by
  have key : ∀ a, shift_deriv.repr D a = D (τ a) := by
    intro a
    conv_rhs => rw [← shift_deriv.sum_repr D]
    rw [linear_combination_derivations_apply_derivation_determinant_approximation]
    simp [homogeneous_poly_deriv_at_zero]
  conv_lhs => rw [← shift_deriv.sum_repr D]
  simp_rw [key]

theorem vandermonde_derivations_determinant_identity {τ : Fin n → K} {shift_deriv : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (homogeneous_poly_deriv_at_zero : ∀ a b, shift_deriv b (τ a) = if a = b then 1 else 0) (d : Fin n → Derivation ℚ K K)
    (u : Fin n → K) :
    wronskian_determinant_valuation_wronskian_derivation_main d u = wronskian_determinant_valuation_wronskian_derivation_main (fun j => shift_deriv j) u * (Matrix.of fun j l => d l (τ j)).det := by
  unfold wronskian_determinant_valuation_wronskian_derivation_main
  rw [← Matrix.det_mul]
  congr 1
  ext i l
  rw [Matrix.mul_apply, Matrix.of_apply, derivation_expansion_in_dual_basis_derivation_determinant_approximation_2 homogeneous_poly_deriv_at_zero (d l), linear_combination_derivations_apply_derivation_determinant_approximation]
  simp only [Matrix.of_apply, mul_comm]

theorem basis_determinant_inverse {τ : Fin n → K} {shift_deriv : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (homogeneous_poly_deriv_at_zero : ∀ a b, shift_deriv b (τ a) = if a = b then 1 else 0) (d : Fin n → Derivation ℚ K K)
    {y : Fin n → K}
    (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) :
    wronskian_determinant_valuation_wronskian_derivation_main (fun j => shift_deriv j) y * (Matrix.of fun j l => d l (τ j)).det = 1 := by
  rw [← vandermonde_derivations_determinant_identity homogeneous_poly_deriv_at_zero d y]
  unfold wronskian_determinant_valuation_wronskian_derivation_main
  have h1 : (Matrix.of fun i l => d l (y i)) = (1 : Matrix (Fin n) (Fin n) K) := by
    ext i l
    rw [Matrix.of_apply, hd, Matrix.one_apply]
  rw [h1, Matrix.det_one]

theorem jacobian_determinant_quotient_formula (δ : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    (Matrix.of fun i j => δ j (u i) / u i).det = wronskian_determinant_valuation_wronskian_derivation_main δ u / ∏ i, u i := by
  have h1 : (Matrix.of fun i j => δ j (u i) / u i) =
      Matrix.diagonal (fun i => (u i)⁻¹) * Matrix.of fun i j => δ j (u i) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, div_eq_inv_mul]
  rw [h1, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib, div_eq_inv_mul]
  rfl

end bounded_height_framework.distance_completeness.relation_1_preserves_property
