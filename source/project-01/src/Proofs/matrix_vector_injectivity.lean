import Proofs.matrix_lattice_reduction

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
namespace matrix_vector_injectivity

variable {F : Type} [Field F] {s r : ℕ}

theorem mulVec_injective_matrix_vector_injectivity (x : Fin s ⊕ Fin r → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (hx : ∀ l, x l ≠ 0)
    (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0) :
    Function.Injective (scaled_matrix_by_vector x V).mulVec := by
  intro a b h
  funext j
  have h' := congrFun h (.inl j)
  simp only [Matrix.mulVec, dotProduct, scaled_matrix_by_vector, hV, ite_div, one_div, zero_div, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
  exact mul_left_cancel₀ (inv_ne_zero (hx _)) h'

theorem vecMul_div_eq_mul (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    (C : Matrix (Fin s) (Fin s) F) (a : Fin s) (l : Fin s ⊕ Fin r) :
    Matrix.vecMul (fun b => C b a) V l / x l = (scaled_matrix_by_vector x V * C) l a := by
  simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, scaled_matrix_by_vector, Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by ring

end matrix_vector_injectivity

open matrix_vector_injectivity in
theorem matrix_reduction_implies_extension_exists : matrix_vector_injectivity := by
  intro exists_orthogonal_nilpotent_element F _ _ k s r x V Φ S J _ hx hV h_val_bound_13 hns
  obtain ⟨C, L, hC, hmono, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hsum, finite_order_impl⟩ := exists_orthogonal_nilpotent_element F (Fin s ⊕ Fin r) s (scaled_matrix_by_vector x V) Φ S
    (mulVec_injective_matrix_vector_injectivity x V hx hV) fun w => ⟨(h_val_bound_13 w).1, (h_val_bound_13 w).2.1, (h_val_bound_13 w).2.2.1⟩
  refine ⟨scaled_matrix_by_vector x V * C, L, ⟨⟨C, hC, rfl⟩, hmono, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hsum, finite_order_impl⟩, fun a => ?_⟩
  by_contra hle
  replace hle := not_lt.mp hle
  refine hns ⟨fun b => C b a, fun h0 => hC (Matrix.det_eq_zero_of_column_eq_zero a
    fun b => congrFun h0 b), fun w => (h_val_bound_13 w).2.2.2 _ fun l => ?_, fun w l => ?_⟩
  · have h_sum_elim_eq : (fun l => Matrix.vecMul (fun b => C b a) V l / x l) =
        fun l => (scaled_matrix_by_vector x V * C) l a := funext (vecMul_div_eq_mul x V C a)
    rw [h_sum_elim_eq]
    exact (homogeneous_poly_eval_bound_galois_valuation_analytic_structure l a).1 w
  · rw [vecMul_div_eq_mul]
    exact ((homogeneous_poly_eval_bound_galois_valuation_analytic_structure l a).2 w).trans (Real.exp_le_exp.mpr hle)

end bounded_height_framework_2.witt_vector_valuation_filtration
