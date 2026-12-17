module
public import Proofs.det_over_linear_form
import Proofs.commuting_matrix_scalar

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

theorem matrix_classification_up_to_sign (hp : p ≠ 2) {J J' g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) (hJ' : trace_zero_nonsingular_det J') (det_bound_divisibility : J'.det = J.det) (gj_nonneg : g * J = J * g)
    (h_commute : g * J' = J' * g) (hg : ¬ is_scalar_matrix g) : J' = J ∨ J' = -J := by
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp h2)
  have h_det_bound_3 : J.det ≠ 0 := by simpa using left_kernel_of_one_minus_eps.2 0
  have hJs : ∀ c : ZMod p, J ≠ c • 1 := by
    rintro c rfl
    have pred_trace : c * 2 = 0 := by simpa [Matrix.trace_smul] using left_kernel_of_one_minus_eps.1
    have hc : c = 0 := (mul_eq_zero.mp pred_trace).resolve_right two
    apply h_det_bound_3
    simp [hc]
  have hgs : ∀ c : ZMod p, g ≠ c • 1 := fun c hc => hg ⟨c, hc⟩
  obtain ⟨x, y, hxy⟩ := commuting_matrix_is_linear_combination hJs gj_nonneg
  obtain ⟨u, v, huv⟩ := commuting_matrix_is_linear_combination hgs h_commute.symm
  have h_ideal_eq_8 : J' = (u + v * x) • 1 + (v * y) • J := by
    rw [huv, hxy]
    module
  have pred_trace : (u + v * x) * 2 = 0 := by
    have := hJ'.1
    rw [h_ideal_eq_8] at this
    simpa [Matrix.trace_add, Matrix.trace_smul, left_kernel_of_one_minus_eps.1] using this
  have hc : u + v * x = 0 := (mul_eq_zero.mp pred_trace).resolve_right two
  rw [hc, zero_smul, zero_add] at h_ideal_eq_8
  have hw : (v * y) * (v * y) = 1 := by
    have := det_bound_divisibility
    rw [h_ideal_eq_8, Matrix.det_smul, Fintype.card_fin] at this
    have h1 : ((v * y) ^ 2 - 1) * J.det = 0 := by rw [sub_mul, this]; ring
    have h2 := (mul_eq_zero.mp h1).resolve_right h_det_bound_3
    rw [sub_eq_zero, sq] at h2
    exact h2
  rcases mul_self_eq_one_iff.mp hw with h | h
  · left
    rw [h_ideal_eq_8, h, one_smul]
  · right
    rw [h_ideal_eq_8, h, neg_one_smul]

end valuation_height_bounds_4.entropy_structure
