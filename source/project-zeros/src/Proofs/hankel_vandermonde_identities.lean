module
public import Proofs.step_function_matrix_poly
import Proofs.coeff_vector_degree_bound

@[expose] public section

open Polynomial
open scoped BigOperators Kronecker
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace tensor_product_vandermonde_submodule
variable {A : Type} [CommRing A] {μ ι κ : Type}

def summand_weight (A : Type) [CommRing A] (e e' n : ℕ) : Matrix (Fin n) (Fin e × Fin e') A := fun r q =>
  if (r : ℕ) = q.1 + q.2 then 1 else 0

theorem matrix_vandermonde_entry {e e' n : ℕ} (t : Matrix μ (Fin n) A) (m : μ) (i : Fin e) (j : Fin e')
    (h : (i : ℕ) + j < n) : (t * summand_weight A e e' n) m (i, j) = t m ⟨i + j, h⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i + j, h⟩] <;> simp_all [summand_weight, Fin.ext_iff]

theorem matrix_tensor_coeff_product {e e' n : ℕ} (t : Matrix (Fin e) ι A) (t' : Matrix (Fin e') κ A) (r :
    Fin n) (i : ι)
    (j : κ) {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e') (ht : ∀ a, t a i = f.coeff a)
    (ht' : ∀ b, t' b j = f'.coeff b) : (summand_weight A e e' n * t ⊗ₖ t') r (i, j) = (f * f').coeff r := by
  conv_rhs => rw [← charpoly_coeff_vector_truncation.poly_eq_coeff_sum hf,
    ← charpoly_coeff_vector_truncation.poly_eq_coeff_sum hf']
  rw [Finset.sum_mul_sum, finsetSum_coeff, Matrix.mul_apply,
      Fintype.sum_prod_type]; simp only [finsetSum_coeff]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm, ← C_mul, ← pow_add, coeff_C_mul_X_pow]
  simp only [summand_weight, Matrix.kroneckerMap_apply, ht, ht']; split_ifs <;> ring_nf

theorem hankel_tensor_commutation {q q' : A[X]} {d d' e e' : ℕ} (hq : q.natDegree + d < e) (hq' : q'.natDegree
    + d' < e')
    (n : ℕ) : summand_weight A e e' n * poly_coeff_matrix_matrix_step_filtration_foundations q (d + 1) e ⊗ₖ poly_coeff_matrix_matrix_step_filtration_foundations q' (d' + 1) e' =
      poly_coeff_matrix_matrix_step_filtration_foundations (q * q') (d + d' + 1) n * summand_weight A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  have deg {p : A[X]} {c e : ℕ} (k : Fin (c + 1)) (h : p.natDegree + c < e) :
      (p * X ^ (k : ℕ)).degree < ((e : ℕ) : WithBot ℕ) :=
    (charpoly_coeff_vector_truncation.product_degree_bound_charpoly_coeff_vector_truncation_4 le_rfl (charpoly_coeff_vector_truncation.pow_X_degree_lt k)).trans_le
      (by exact_mod_cast (show c + 1 + p.natDegree ≤ e by omega))
  rw [matrix_vandermonde_entry _ _ _ _ (by omega),
    matrix_tensor_coeff_product _ _ _ _ _ (deg i hq) (deg j hq') (fun _ => rfl) (fun _ => rfl)]
  simp only [poly_coeff_matrix_matrix_step_filtration_foundations, pow_add]; ring_nf

theorem vandermonde_tensor_hankel_commutation (g : Matrix (Fin 2) (Fin 2) A) (d d' : ℕ) :
    summand_weight A (d + 1) (d' + 1) (d + d' + 1) * matrix_from_poly_coeffs g (d + 1) ⊗ₖ matrix_from_poly_coeffs g (d' + 1) =
      matrix_from_poly_coeffs g (d + d' + 1) * summand_weight A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  rw [matrix_vandermonde_entry _ _ _ _ (by omega), matrix_tensor_coeff_product _ _ _ _ _
      (charpoly_coeff_vector_truncation.monomial_product_degree_lt g i)
    (charpoly_coeff_vector_truncation.monomial_product_degree_lt g j) (fun _ => rfl) (fun _ => rfl)]
  simp only [matrix_from_poly_coeffs]
  rw [show d + d' + 1 - 1 - (i + j : ℕ) = (d + 1 - 1 - i) + (d' + 1 - 1 - j) by omega]
  congr 1; ring_nf

theorem pair_hankel_vandermonde_identity (p : A × A) (d d' : ℕ) :
    row_vector_from_pair p (d + d' + 1) * summand_weight A (d + 1) (d' + 1) (d + d' + 1) =
      ite_choice A (fun _ : Unit => ((), ())) * row_vector_from_pair p (d + 1) ⊗ₖ row_vector_from_pair p (d' + 1) := by
  ext r ⟨i, j⟩
  rw [matrix_vandermonde_entry _ _ _ _ (by omega)]; simp [Matrix.mul_apply, ite_choice, row_vector_from_pair,
      Matrix.kroneckerMap_apply]
  rw [show d + d' - (i + j : ℕ) = (d - i) + (d' - j) by omega]; ring_nf

end tensor_product_vandermonde_submodule
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
