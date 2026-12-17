module
public import Proofs.isotropic_vectors_mod_p

public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 Matrix
open scoped MatrixGroups

namespace injective_first_column

variable {p : ℕ} [Fact p.Prime]

theorem sl2_conj_j_exists_scalar {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ stabilizer_orbit_set J) : ∃ s : ZMod p, s * s = 1 ∧ g.1 * J = s • (J * g.1) := by
  simp only [stabilizer_orbit_set, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · exact ⟨1, one_mul 1, by rw [h, one_smul]⟩
  · exact ⟨-1, by ring, by rw [h, neg_smul, one_smul]⟩

theorem adjugate_preserves_conjugation {J A : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p} (hs : s * s = 1)
    (hA : A.det = 1) (h : A * J = s • (J * A)) : A.adjugate * J = s • (J * A.adjugate) := by
  have h1 : A.adjugate * A = 1 := by rw [adjugate_mul, hA, one_smul]
  have h2 : A * A.adjugate = 1 := by rw [mul_adjugate, hA, one_smul]
  have comap_eq_p : J * A = s • (A * J) := by rw [h, smul_smul, hs, one_smul]
  calc A.adjugate * J = A.adjugate * (J * A) * A.adjugate := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
    _ = s • (J * A.adjugate) := by
        rw [comap_eq_p, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem adjugate_mul_conjugation {J A B : Matrix (Fin 2) (Fin 2) (ZMod p)} {s s' : ZMod p}
    (hs : s * s = 1) (hA : A.det = 1) (a_prod_dvd_j : A * J = s • (J * A)) (h_bound_cj : B * J = s' • (J * B)) :
    A.adjugate * B * J = (s * s') • (J * (A.adjugate * B)) := by
  rw [Matrix.mul_assoc, h_bound_cj, Matrix.mul_smul, ← Matrix.mul_assoc, adjugate_preserves_conjugation hs hA a_prod_dvd_j,
    Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm s' s]

theorem upper_right_entry_zero (hp : p ≠ 2) {J H : Matrix (Fin 2) (Fin 2) (ZMod p)} {σ : ZMod p}
    (hσ : σ * σ = 1) (pred_trace : J.trace = 0) (det_bound_divisibility : J.det ≠ 0) (block_matrix_product_first_entry : H 0 0 = 1) (frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : H 1 0 = 0)
    (h_block_one : H 1 1 = 1) (h_height_nonneg_3 : H * J = σ • (J * H)) : H 0 1 = 0 := by
  have two : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp)
  rw [trace_fin_two] at pred_trace
  rw [det_fin_two] at det_bound_divisibility
  have h_eq_at_zero := congrFun (congrFun h_height_nonneg_3 0) 0
  have h_congr_eval := congrFun (congrFun h_height_nonneg_3 0) 1
  have congr_fun_eval := congrFun (congrFun h_height_nonneg_3 1) 0
  simp only [mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, block_matrix_product_first_entry, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_block_one] at h_eq_at_zero h_congr_eval congr_fun_eval
  by_contra ht
  apply det_bound_divisibility
  rcases mul_self_eq_one_iff.mp hσ with rfl | rfl
  · have hc : J 1 0 = 0 := by
      have : H 0 1 * J 1 0 = 0 := by linear_combination h_eq_at_zero
      exact (mul_eq_zero.mp this).resolve_left ht
    have ha : J 0 0 = 0 := by
      have : (2 * H 0 1) * J 0 0 = 0 := by linear_combination -h_congr_eval + H 0 1 * pred_trace
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two ht)
    rw [ha, hc]; ring
  · have hc : J 1 0 = 0 := by
      have : 2 * J 1 0 = 0 := by linear_combination congr_fun_eval
      exact (mul_eq_zero.mp this).resolve_left two
    have ha : J 0 0 = 0 := by
      have : 2 * J 0 0 = 0 := by linear_combination h_eq_at_zero - H 0 1 * hc
      exact (mul_eq_zero.mp this).resolve_left two
    rw [ha, hc]; ring

end injective_first_column

open injective_first_column in
theorem injective_first_column_holds : injective_first_column := by
  intro p _ hp J pred_trace det_bound_divisibility g hg g' hg' h_val_bound_9 eval_sum_result
  obtain ⟨s, hs, gj_nonneg⟩ := sl2_conj_j_exists_scalar hg
  obtain ⟨s', hs', h_log_bound_25⟩ := sl2_conj_j_exists_scalar hg'
  have hA : g.1.det = 1 := g.2
  have hB : g'.1.det = 1 := g'.2
  have h_height_nonneg_3 := adjugate_mul_conjugation hs hA gj_nonneg h_log_bound_25
  have hσ : (s * s') * (s * s') = 1 := by linear_combination (s' * s') * hs + hs'
  have hA' := hA
  have hB' := hB
  rw [det_fin_two] at hA' hB'
  have block_matrix_product_first_entry : (g.1.adjugate * g'.1) 0 0 = 1 := by
    simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    linear_combination hA' + g.1 0 1 * eval_sum_result - g.1 1 1 * h_val_bound_9
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : (g.1.adjugate * g'.1) 1 0 = 0 := by
    simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    linear_combination g.1 1 0 * h_val_bound_9 - g.1 0 0 * eval_sum_result
  have h_block_one : (g.1.adjugate * g'.1) 1 1 = 1 := by
    simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    linear_combination hB' + g'.1 1 1 * h_val_bound_9 - g'.1 0 1 * eval_sum_result
  have h_upper_unipotent_apply := upper_right_entry_zero hp hσ pred_trace det_bound_divisibility block_matrix_product_first_entry frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant h_block_one h_height_nonneg_3
  have hH : g.1.adjugate * g'.1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block_matrix_product_first_entry, h_upper_unipotent_apply, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_block_one]
  apply Subtype.ext
  calc g.1 = g.1 * (g.1.adjugate * g'.1) := by rw [hH, Matrix.mul_one]
    _ = g'.1 := by rw [← Matrix.mul_assoc, mul_adjugate, hA, one_smul, Matrix.one_mul]

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
