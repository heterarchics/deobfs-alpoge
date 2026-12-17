module
public import Proofs.commuting_matrix_structure

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private lemma nat_cast_ne_zero_in_zmod {n : ℕ} (hn : 0 < n) (h : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => absurd (Nat.le_of_dvd hn hd) (by omega)

private lemma two_ne_zero_in_zmod (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have h := (Fact.out : p.Prime).two_le
  exact_mod_cast nat_cast_ne_zero_in_zmod (p := p) (n := 2) (by norm_num) (by omega)

private lemma J_one_one_eq_neg_J_zero_zero (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) : J 1 1 = -J 0 0 := by
  have h := left_kernel_of_one_minus_eps.1
  rw [Matrix.trace_fin_two] at h
  linear_combination h

private lemma J_off_diagonal_nonzero (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) : J 0 1 * J 1 0 ≠ 0 := by
  intro h0
  apply left_kernel_of_one_minus_eps.2 (J 0 0)
  rw [Matrix.det_fin_two, J_one_one_eq_neg_J_zero_zero left_kernel_of_one_minus_eps]
  linear_combination -h0

private lemma identity_matrix_zero_one_is_zero : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = 0 :=
  Matrix.one_apply_ne (by decide)

private lemma identity_matrix_one_zero_is_zero : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 :=
  Matrix.one_apply_ne (by decide)

theorem trace_zero_nonsingular_det.one_plus_J_det_trace_nonzero (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) (hp : p ≠ 2) :
    (1 + J).det ≠ 0 ∧ (1 + J).trace ≠ 0 ∧ ¬ is_scalar_matrix (1 + J) := by
  have hd_one_one := J_one_one_eq_neg_J_zero_zero left_kernel_of_one_minus_eps
  refine ⟨?_, ?_, ?_⟩
  · have e : (1 + J).det = 1 ^ 2 + J.det := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, identity_matrix_zero_one_is_zero, identity_matrix_one_zero_is_zero, hd_one_one]
      ring
    rw [e]
    exact left_kernel_of_one_minus_eps.2 1
  · have e : (1 + J).trace = 2 := by
      rw [Matrix.trace_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, hd_one_one]
      ring
    rw [e]
    exact two_ne_zero_in_zmod hp
  · rintro ⟨s, hs⟩
    have e := congrFun (congrFun hs 0) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, identity_matrix_zero_one_is_zero, smul_eq_mul, mul_zero,
      zero_add] at e
    exact J_off_diagonal_nonzero left_kernel_of_one_minus_eps (by rw [e, zero_mul])

theorem trace_zero_nonsingular_det.adjugate_trace_anti_commute_J (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : α * J = -(J * α)) : (α.adjugate * (1 + J)).trace = 0 := by
  have hd_one_one := J_one_one_eq_neg_J_zero_zero left_kernel_of_one_minus_eps
  have block_matrix_product_first_entry := congrFun (congrFun h 0) 0
  have h_upper_unipotent_apply := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, hd_one_one] at block_matrix_product_first_entry h_upper_unipotent_apply
  have pred_trace : α 0 0 + α 1 1 = 0 := by
    have e : J 0 1 * (α 0 0 + α 1 1) = 0 := by linear_combination h_upper_unipotent_apply
    exact (mul_eq_zero.1 e).resolve_left (left_ne_zero_of_mul (J_off_diagonal_nonzero left_kernel_of_one_minus_eps))
  rw [Matrix.trace_fin_two, Matrix.adjugate_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply_eq,
    identity_matrix_zero_one_is_zero, identity_matrix_one_zero_is_zero, hd_one_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  linear_combination (1 + J 0 0) * pred_trace - block_matrix_product_first_entry

private lemma exists_anticommuting_K_with_nonvanishing_trace (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) (h2 : (2 : ZMod p) ≠ 0) (t : ZMod p)
    (ht : t ≠ 0) (h1 : 1 + t ^ 2 * (J 0 1 * J 1 0) ≠ 0) :
    ∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K) ∧ (1 + K).det ≠ 0 ∧ (1 + K).trace ≠ 0 ∧
      ¬ is_scalar_matrix (1 + K) ∧ ∀ y : ZMod p, ((y • J).adjugate * (1 + K)).trace = 0 := by
  have hd_one_one := J_one_one_eq_neg_J_zero_zero left_kernel_of_one_minus_eps
  have hbc := J_off_diagonal_nonzero left_kernel_of_one_minus_eps
  refine ⟨!![0, t * J 0 1; -(t * J 1 0), 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (!![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det =
        t ^ 2 * (J 0 1 * J 1 0) := by
      rw [Matrix.det_fin_two_of]
      ring
    rw [e]
    exact mul_ne_zero (pow_ne_zero 2 ht) hbc
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hd_one_one] <;> ring
  · have e : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det =
        1 + t ^ 2 * (J 0 1 * J 1 0) := by
      rw [Matrix.det_fin_two]
      simp
      ring
    rw [e]
    exact h1
  · have e : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).trace = 2 := by
      rw [Matrix.trace_fin_two]
      simp
      norm_num
    rw [e]
    exact h2
  · rintro ⟨s, hs⟩
    have e := congrFun (congrFun hs 0) 1
    have e1 : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = t * J 0 1 := by
      simp
    have e2 : (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) 0 1 = 0 := by
      simp
    rw [e1, e2] at e
    exact mul_ne_zero ht (left_ne_zero_of_mul hbc) e
  · intro y
    rw [Matrix.trace_fin_two, Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hd_one_one]
    ring

theorem trace_zero_nonsingular_det.exists_anticommuting_K_for_prime_ge_5 (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) (hp : 5 ≤ p) :
    ∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K) ∧ (1 + K).det ≠ 0 ∧ (1 + K).trace ≠ 0 ∧
      ¬ is_scalar_matrix (1 + K) ∧ ∀ y : ZMod p, ((y • J).adjugate * (1 + K)).trace = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_in_zmod (by omega)
  by_cases h1 : 1 + J 0 1 * J 1 0 = 0
  · refine exists_anticommuting_K_with_nonvanishing_trace left_kernel_of_one_minus_eps h2 2 h2 ?_
    intro h0
    have h3 : ((3 : ℕ) : ZMod p) ≠ 0 := nat_cast_ne_zero_in_zmod (by norm_num) (by omega)
    apply h3
    push_cast
    linear_combination 4 * h1 - h0
  · exact exists_anticommuting_K_with_nonvanishing_trace left_kernel_of_one_minus_eps h2 1 one_ne_zero (by rwa [one_pow, one_mul])

end valuation_height_bounds_4.entropy_structure
