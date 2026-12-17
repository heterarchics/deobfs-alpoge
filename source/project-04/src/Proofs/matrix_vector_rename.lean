module
public import Proofs.p_adic_lattice_points

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds

open Matrix MvPolynomial

namespace matrix_action_triple_index_compat

variable {p : ℕ}

private theorem vecMul_injective_x {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : IsUnit g) :
    Function.Injective (· ᵥ* g) := by
  intro x y hxy
  have det_bound_divisibility : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hg
  have h := congrArg (· ᵥ* g⁻¹) hxy
  simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv g det_bound_divisibility] using h

private theorem matrix_mul_row_eq_vec_mul (m g : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) :
    (m * g) i = m i ᵥ* g := by
  funext j
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

private theorem matrix_action_compatible_with_triple_index (g : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : Fin 2 → ZMod 2) (v : Fin 2 → ZMod p) :
    matrix_action_on_points g ∘ triple_index_map h v = triple_index_map h (v ᵥ* g) := by
  funext i
  fin_cases i <;> rfl

private theorem rename_composition_matrix_vector (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : Fin 2 → ZMod 2)
    (v : Fin 2 → ZMod p) (P : MvPolynomial (Fin 3) ℤ) :
    rename (matrix_action_on_points g) (rename (triple_index_map h v) P) = rename (triple_index_map h (v ᵥ* g)) P := by
  rw [rename_rename, matrix_action_compatible_with_triple_index]

end matrix_action_triple_index_compat

open matrix_action_triple_index_compat in
theorem is_polynomial_coefficient_valuation_bounds_3 : matrix_action_triple_index_compat := by
  intro p _ Q N S b a k g hg hS
  have hinj := vecMul_injective_x hg
  obtain ⟨u, rfl⟩ := hg
  unfold composed_polynomial
  rw [map_sum]
  apply Fintype.sum_equiv (Units.mulRight u)
  intro m
  simp only [Units.mulRight_apply, map_mul, map_sum, map_sub, map_pow, map_natCast, map_ofNat,
    algHom_C, rename_X, rename_composition_matrix_vector, matrix_mul_row_eq_vec_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hS i m, Finset.sum_image fun x _ y _ hxy => hinj hxy]
  rfl
end valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds
