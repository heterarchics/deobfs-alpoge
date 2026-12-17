module
public import Proofs.diophantine_approx_bound_6

@[expose] public section

noncomputable section
namespace bounded_height_framework.derivation_valuation_main.gaussian_space_structure
open diophantine_approximation_height_bounds

def pair_matrix (P : Pair) (v : Fin P.n → P.K) : Matrix (Fin P.n) (Fin P.n) P.K :=
  Matrix.of fun l j => P.shift_deriv j (v l) / v l

def pair_derivation (P : Pair) (v : Fin P.n → P.K) (i : Fin P.n) : Derivation ℚ P.K P.K :=
  ∑ j, (pair_matrix P v)⁻¹ j i • P.shift_deriv j

theorem pair_derivation_apply (P : Pair) (v : Fin P.n → P.K) (i : Fin P.n) (w : P.K) :
    pair_derivation P v i w = ∑ j, (pair_matrix P v)⁻¹ j i * P.shift_deriv j w := by
  rw [pair_derivation, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp

theorem matrix_ratio_eq_vandermonde_times_inverse (P : Pair) (v : Fin P.n → P.K) (w : Fin P.n → P.K) :
    (Matrix.of fun l i => pair_derivation P v i (w l) / w l) = pair_matrix P w * (pair_matrix P v)⁻¹ := by
  ext l i
  simp only [Matrix.of_apply, Matrix.mul_apply, pair_derivation_apply, pair_matrix, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem vandermonde_det_ratio_formula (P : Pair) (v : Fin P.n → P.K) (boolean_component_weight : P.determinant_ratio v ≠ 0)
    (w : Fin P.n → P.K) :
    P.determinant_ratio w = (Matrix.of fun l i => pair_derivation P v i (w l) / w l).det * P.determinant_ratio v := by
  have hu : IsUnit (pair_matrix P v).det := isUnit_iff_ne_zero.2 boolean_component_weight
  change (pair_matrix P w).det = _ * (pair_matrix P v).det
  rw [matrix_ratio_eq_vandermonde_times_inverse, ← Matrix.det_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
    Matrix.mul_one]

theorem vandermonde_update_formula (P : Pair) (v : Fin P.n → P.K) (boolean_component_weight : P.determinant_ratio v ≠ 0) (i : Fin P.n)
    (w : P.K) :
    P.determinant_ratio (Function.update v i w) = pair_derivation P v i w / w * P.determinant_ratio v := by
  have hu : IsUnit (pair_matrix P v).det := isUnit_iff_ne_zero.2 boolean_component_weight
  set c : Fin P.n → P.K := fun l => pair_derivation P v l w / w
  have hc : c = Matrix.vecMul (fun j => P.shift_deriv j w / w) (pair_matrix P v)⁻¹ := by
    funext l
    simp only [c, Matrix.vecMul, dotProduct, pair_derivation_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have height_bound_bilinear : (fun j => P.shift_deriv j w / w) = ∑ l, c l • pair_matrix P v l := by
    have h : ∑ l, c l • pair_matrix P v l = Matrix.vecMul c (pair_matrix P v) := by
      funext j
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [h, hc, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  have hM : pair_matrix P (Function.update v i w) =
      (pair_matrix P v).updateRow i (∑ l, c l • pair_matrix P v l) := by
    rw [← height_bound_bilinear]
    ext l j
    by_cases hl : l = i
    · subst hl
      simp [pair_matrix]
    · simp [pair_matrix, hl]
  change (pair_matrix P (Function.update v i w)).det = _
  rw [hM, Matrix.det_updateRow_sum, smul_eq_mul]
  rfl

end bounded_height_framework.derivation_valuation_main.gaussian_space_structure
