module
public import Proofs.torsion_bound_weierstrass

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem trace_zero_nonsingular_det.J_squared_det_identity (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) : J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have ht : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using left_kernel_of_one_minus_eps.1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  · linear_combination J 0 0 * ht
  · linear_combination J 0 1 * ht
  · linear_combination J 1 0 * ht
  · linear_combination J 1 1 * ht

theorem trace_zero_nonsingular_det.J_det_nonzero (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) : J.det ≠ 0 := by
  simpa using left_kernel_of_one_minus_eps.2 0

theorem trace_zero_nonsingular_det.neg_det_not_square (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) (a : ZMod p) : a ^ 2 ≠ -J.det := by
  intro h
  exact left_kernel_of_one_minus_eps.2 a (by rw [h]; ring)

theorem trace_zero_nonsingular_det.off_diagonal_product_nonzero (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) : J 0 1 * J 1 0 ≠ 0 := by
  intro h
  have ht : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using left_kernel_of_one_minus_eps.1
  apply left_kernel_of_one_minus_eps.2 (J 0 0)
  rw [Matrix.det_fin_two]
  linear_combination J 0 0 * ht - h

theorem trace_zero_nonsingular_det.not_predicate_when_p_ne_two (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) (hp : p ≠ 2) : ¬ is_scalar_matrix J := by
  rintro ⟨c, hc⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  have hc0 : c = 0 := by
    have ht := left_kernel_of_one_minus_eps.1
    rw [hc] at ht
    have ht' : c = 0 ∨ (2 : ZMod p) = 0 := by simpa [Matrix.trace_fin_two] using ht
    exact ht'.resolve_right h2
  apply trace_zero_nonsingular_det.J_det_nonzero left_kernel_of_one_minus_eps
  rw [hc, hc0]
  simp

end valuation_height_bounds_4.entropy_structure
