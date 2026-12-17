module

public import Proofs.step_function_matrix_poly
import Proofs.coeff_vector_poly_degree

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

theorem vandermonde_mul_col_entry {e e' n : ℕ} (t : Matrix μ (Fin n) A) (m : μ) (i : Fin e) (j : Fin e')
    (h : (i : ℕ) + j < n) : (t * summand_weight A e e' n) m (i, j) = t m ⟨i + j, h⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i + j, h⟩ (fun r _ hr => ?_) (by simp)]
  · simp [summand_weight]
  · rw [summand_weight, ite_eq_right fun h' => hr (Fin.ext h'), mul_zero]

theorem vandermonde_mul_tensor_coeff {e e' n : ℕ} (t : Matrix (Fin e) ι A) (t' : Matrix (Fin e') κ A) (r : Fin n) (i : ι)
    (j : κ) {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e') (ht : ∀ a, t a i = f.coeff a)
    (ht' : ∀ b, t' b j = f'.coeff b) : (summand_weight A e e' n * t ⊗ₖ t') r (i, j) = (f * f').coeff r := by
  conv_rhs => rw [← charpoly_coeff_vector_truncation.coeff_vector_reconstruct hf, ← charpoly_coeff_vector_truncation.coeff_vector_reconstruct hf', Finset.sum_mul_sum]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, finsetSum_coeff, Matrix.kroneckerMap_apply, ht, ht']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm, ← C_mul, ← pow_add, coeff_C_mul_X_pow, summand_weight]
  simp

theorem vandermonde_mul_tensor_decomp {q q' : A[X]} {d d' e e' : ℕ} (hq : q.natDegree + d < e) (hq' : q'.natDegree + d' < e')
    (n : ℕ) : summand_weight A e e' n * poly_shift_matrix q (d + 1) e ⊗ₖ poly_shift_matrix q' (d' + 1) e' =
      poly_shift_matrix (q * q') (d + d' + 1) n * summand_weight A (d + 1) (d' + 1) (d + d' + 1) := by
  have deg {q : A[X]} {d e : ℕ} (hq : q.natDegree + d < e) (i : Fin (d + 1)) :
      degree (q * X ^ (i : ℕ)) < (e : WithBot ℕ) :=
    (charpoly_coeff_vector_truncation.product_degree_bound_charpoly_coeff_vector_truncation_3 (q := q) le_rfl (charpoly_coeff_vector_truncation.monomial_degree_lt_charpoly_coeff_vector_truncation i)).trans_le (Nat.cast_le.2 (by omega))
  ext r ⟨i, j⟩
  rw [vandermonde_mul_tensor_coeff _ _ r i j (deg hq i) (deg hq' j) (fun _ => rfl) fun _ => rfl,
    vandermonde_mul_col_entry _ _ i j (by omega), poly_shift_matrix, mul_mul_mul_comm, pow_add]

theorem vandermonde_commutes_with_block (g : Matrix (Fin 2) (Fin 2) A) (d d' : ℕ) :
    summand_weight A (d + 1) (d' + 1) (d + d' + 1) * matrix_to_companion_matrix g (d + 1) ⊗ₖ matrix_to_companion_matrix g (d' + 1) =
      matrix_to_companion_matrix g (d + d' + 1) * summand_weight A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  rw [vandermonde_mul_tensor_coeff _ _ r i j (charpoly_coeff_vector_truncation.mixed_power_degree_bound g i) (charpoly_coeff_vector_truncation.mixed_power_degree_bound g j) (fun _ => rfl) fun _ => rfl,
    vandermonde_mul_col_entry _ _ i j (by omega), matrix_to_companion_matrix, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d + 1 - 1 - i + (d' + 1 - 1 - j) = d + d' + 1 - 1 - (i + j) by omega]

theorem vandermonde_pair_tensor_identity (p : A × A) (d d' : ℕ) :
    pair_to_monomial_matrix p (d + d' + 1) * summand_weight A (d + 1) (d' + 1) (d + d' + 1) =
      if_then_pick A (fun _ : Unit => ((), ())) * pair_to_monomial_matrix p (d + 1) ⊗ₖ pair_to_monomial_matrix p (d' + 1) := by
  ext u ⟨i, j⟩
  rw [vandermonde_mul_col_entry _ _ i j (by omega), Matrix.mul_apply, Fintype.sum_subsingleton _ ((), ()),
    Matrix.kroneckerMap_apply, pair_to_monomial_matrix, pair_to_monomial_matrix, pair_to_monomial_matrix, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d + 1 - 1 - i + (d' + 1 - 1 - j) = d + d' + 1 - 1 - (i + j) by omega]
  simp [if_then_pick]

end tensor_product_vandermonde_submodule
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
