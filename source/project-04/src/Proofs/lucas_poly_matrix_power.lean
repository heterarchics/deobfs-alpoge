module
public import Proofs.trace_zero_det_identity

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open Matrix Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private noncomputable def lucas_sequence_pair (d : ZMod p) : ℕ → Polynomial (ZMod p) × Polynomial (ZMod p)
  | 0 => (1, 0)
  | k + 1 => (X * (lucas_sequence_pair d k).1 + C d * (lucas_sequence_pair d k).2, (lucas_sequence_pair d k).1 + X * (lucas_sequence_pair d k).2)

private theorem matrix_power_via_lucas_polynomials (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) (k : ℕ) (t : ZMod p) :
    (t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k =
      (lucas_sequence_pair (-J.det) k).1.eval t • 1 + (lucas_sequence_pair (-J.det) k).2.eval t • J := by
  induction k with
  | zero => simp [lucas_sequence_pair]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [lucas_sequence_pair, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      trace_zero_nonsingular_det.J_squared_det_identity left_kernel_of_one_minus_eps, smul_smul, eval_add, eval_mul, eval_X, eval_C]
    module

private theorem lucas_poly_degree_and_leading_coeff (d : ZMod p) (k : ℕ) :
    (lucas_sequence_pair d k).1.natDegree ≤ k ∧ (lucas_sequence_pair d k).1.coeff k = 1 ∧
      (lucas_sequence_pair d k).2.natDegree ≤ k - 1 ∧ (lucas_sequence_pair d k).2.coeff (k - 1) = k := by
  induction k with
  | zero => simp [lucas_sequence_pair]
  | succ k ih =>
    obtain ⟨hP, hPc, hQ, one_minus_eps_commutes_with_ad⟩ := ih
    rcases k with _ | m
    · simp [lucas_sequence_pair]
    · have hX : ∀ f : Polynomial (ZMod p), (X * f).natDegree ≤ f.natDegree + 1 := fun f =>
        (natDegree_mul_le).trans (by have := natDegree_X_le (R := ZMod p); omega)
      simp only [Nat.add_sub_cancel] at hQ one_minus_eps_commutes_with_ad ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact natDegree_add_le_of_degree_le ((hX _).trans (by omega))
          ((natDegree_C_mul_le _ _).trans (by omega))
      · rw [lucas_sequence_pair, coeff_add, coeff_X_mul, hPc, coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, add_zero]
      · exact natDegree_add_le_of_degree_le hP ((hX _).trans (by omega))
      · rw [lucas_sequence_pair, coeff_add, coeff_X_mul, hPc, one_minus_eps_commutes_with_ad]
        push_cast
        ring

theorem trace_zero_nonsingular_det.nullstellensatz_homogeneous (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) (k : ℕ) :
    ∃ P Q : Polynomial (ZMod p), Q.natDegree ≤ k - 1 ∧ Q.coeff (k - 1) = k ∧
      ∀ t : ZMod p, (t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k = P.eval t • 1 + Q.eval t • J :=
  ⟨_, _, (lucas_poly_degree_and_leading_coeff _ k).2.2.1, (lucas_poly_degree_and_leading_coeff _ k).2.2.2, matrix_power_via_lucas_polynomials left_kernel_of_one_minus_eps k⟩

end valuation_height_bounds_4.entropy_structure
