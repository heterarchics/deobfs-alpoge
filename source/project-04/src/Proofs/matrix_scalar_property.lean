module
public import Proofs.trace_zero_det_identity

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private theorem scalar_mul_preserves_property_j_invariant_torsion {c : ZMod p} (hc : c ≠ 0) (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    is_scalar_matrix (c • A) ↔ is_scalar_matrix A := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨c⁻¹ * e, ?_⟩
    rw [← smul_smul, ← he, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rintro ⟨e, he⟩
    exact ⟨c * e, by rw [he, smul_smul]⟩

private theorem two_nonzero_mod_p (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

theorem trace_zero_nonsingular_det.det_trace_nonzero_and_not_scalar_for_shifted_matrix (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) :
    ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).det ≠ 0 ∧ ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).trace ≠ 0 ∧
      ¬ is_scalar_matrix ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J) := by
  have pred_trace : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using left_kernel_of_one_minus_eps.1
  have hd : -J.det ≠ 0 := neg_ne_zero.mpr (trace_zero_nonsingular_det.J_det_nonzero left_kernel_of_one_minus_eps)
  have hsq : -J.det - t ^ 2 ≠ 0 := sub_ne_zero.mpr (trace_zero_nonsingular_det.neg_det_not_square left_kernel_of_one_minus_eps t).symm
  refine ⟨?_, ?_, ?_⟩
  · have e : ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).det = -J.det * (-J.det - t ^ 2) := by
      simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_one, mul_zero, zero_add]
      linear_combination (-(J 0 0 * J 1 1 - J 0 1 * J 1 0) * t) * pred_trace
    rw [e]
    exact mul_ne_zero hd hsq
  · have e : ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).trace = 2 * -J.det := by
      simp only [Matrix.trace_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      linear_combination t * pred_trace
    rw [e]
    exact mul_ne_zero (two_nonzero_mod_p hp) hd
  · rintro ⟨c, hc⟩
    apply trace_zero_nonsingular_det.not_predicate_when_p_ne_two left_kernel_of_one_minus_eps hp
    refine (scalar_mul_preserves_property_j_invariant_torsion ht J).mp ⟨c - -J.det, ?_⟩
    rw [sub_smul, ← hc]
    abel_nf

theorem trace_zero_nonsingular_det.adjugate_times_matrix_trace_zero (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) {x y : ZMod p} (hy : y ≠ 0) :
    ((x • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + y • J).adjugate * ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + (x / y) • J)).trace = 0 := by
  have ht : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using left_kernel_of_one_minus_eps.1
  have hu : y * (x / y) = x := by field_simp
  simp only [Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_one, mul_zero, zero_add,
    Matrix.det_fin_two]
  linear_combination (x * (x / y) + y * (J 0 1 * J 1 0 - J 0 0 * J 1 1)) * ht
    - 2 * (J 0 1 * J 1 0 - J 0 0 * J 1 1) * hu

theorem trace_zero_nonsingular_det.scalar_normalization_preserves_power_property {x y : ZMod p} (hy : y ≠ 0) (k : ℕ) :
    is_scalar_matrix ((x • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + y • J) ^ k) ↔ is_scalar_matrix (((x / y) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k) := by
  have e : x • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + y • J = y • ((x / y) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ x hy]
  rw [e, smul_pow]
  exact scalar_mul_preserves_property_j_invariant_torsion (pow_ne_zero k hy) _

end valuation_height_bounds_4.entropy_structure
