module
public import Proofs.weierstrass_point_map

@[expose] public section

namespace valuation_height_bounds_4

variable {p : ℕ} [Fact p.Prime]

private theorem matrix_linear_combination_entrywise {N R : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : ZMod p} :
    R = a • 1 + b • N ↔ R 0 0 = a + b * N 0 0 ∧ R 0 1 = b * N 0 1 ∧ R 1 0 = b * N 1 0 ∧
      R 1 1 = a + b * N 1 1 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h_val_bound_13, height_zero_one_bound, eval_sum_result, hd_one_one⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h_val_bound_13, height_zero_one_bound, eval_sum_result, hd_one_one]
theorem commuting_matrix_is_linear_combination {N R : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hN : ∀ c : ZMod p, N ≠ c • 1) (h : Commute R N) : ∃ a b : ZMod p, R = a • 1 + b • N := by
  have e : ∀ i j, (R * N) i j = (N * R) i j := fun i j => by rw [h.eq]
  have block_matrix_product_first_entry := e 0 0
  have h_upper_unipotent_apply := e 0 1
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := e 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at block_matrix_product_first_entry h_upper_unipotent_apply frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
  by_cases height_zero_one_bound : N 0 1 = 0
  · by_cases eval_sum_result : N 1 0 = 0
    · have hd : N 0 0 - N 1 1 ≠ 0 := by
        intro hd
        apply hN (N 0 0)
        have hN' : N = N 0 0 • 1 + (0 : ZMod p) • N :=
          matrix_linear_combination_entrywise.2 ⟨by ring, by simp [height_zero_one_bound], by simp [eval_sum_result], by linear_combination -hd⟩
        rwa [zero_smul, add_zero] at hN'
      have mono_order_lt_empty : R 0 1 * (N 0 0 - N 1 1) = 0 := by
        linear_combination -h_upper_unipotent_apply + (R 0 0 - R 1 1) * height_zero_one_bound
      have h_remaining_11 : R 1 0 * (N 0 0 - N 1 1) = 0 := by
        linear_combination frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant - (R 1 1 - R 0 0) * eval_sum_result
      refine ⟨R 0 0 - (R 0 0 - R 1 1) / (N 0 0 - N 1 1) * N 0 0,
        (R 0 0 - R 1 1) / (N 0 0 - N 1 1), matrix_linear_combination_entrywise.2 ⟨by ring, ?_, ?_, ?_⟩⟩
      · rw [height_zero_one_bound, mul_zero]
        exact (mul_eq_zero.mp mono_order_lt_empty).resolve_right hd
      · rw [eval_sum_result, mul_zero]
        exact (mul_eq_zero.mp h_remaining_11).resolve_right hd
      · field_simp
        ring
    · refine ⟨R 0 0 - R 1 0 / N 1 0 * N 0 0, R 1 0 / N 1 0,
        matrix_linear_combination_entrywise.2 ⟨by ring, ?_, by field_simp, ?_⟩⟩
      · field_simp
        linear_combination block_matrix_product_first_entry
      · field_simp
        linear_combination frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
  · refine ⟨R 0 0 - R 0 1 / N 0 1 * N 0 0, R 0 1 / N 0 1,
      matrix_linear_combination_entrywise.2 ⟨by ring, by field_simp, ?_, ?_⟩⟩
    · field_simp
      linear_combination -block_matrix_product_first_entry
    · field_simp
      linear_combination -h_upper_unipotent_apply

theorem double_commuting_matrix_is_scalar {N R X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hN : ∀ c : ZMod p, N ≠ c • 1) (h_s_eq : Commute R N) (galois_root_ge_one : Commute R X)
    (hX : ∀ a b : ZMod p, X ≠ a • 1 + b • N) : ∃ c : ZMod p, R = c • 1 := by
  obtain ⟨a, b, rfl⟩ := commuting_matrix_is_linear_combination hN h_s_eq
  by_cases hb : b = 0
  · exact ⟨a, by simp [hb]⟩
  · exfalso
    have hR : ∀ c : ZMod p, a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + b • N ≠ c • 1 := by
      intro c hc
      apply hN (b⁻¹ * (c - a))
      have h_b_le_n : b • N = (c - a) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [sub_smul, ← hc]
        abel
      rw [mul_smul, ← h_b_le_n, smul_smul, inv_mul_cancel₀ hb, one_smul]
    obtain ⟨a', b', hX'⟩ := commuting_matrix_is_linear_combination hR galois_root_ge_one.symm
    apply hX (a' + b' * a) (b' * b)
    rw [hX']
    module

end valuation_height_bounds_4
