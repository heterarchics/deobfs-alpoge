module
public import Proofs.galois_torsion_weierstrass

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem matrix_congruence_subgroup_element {p : ℕ} [Fact p.Prime] {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hψ : ψ.det ≠ 0) (eval_sum_result : ψ 1 0 = 0) {n₁ n₂ k : ℕ}
    (h_degree_cond : ψ 0 0 * n₁ = ψ 1 1 * n₂) (hk : 0 < k) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (main_result_q_submodule_and_formal_series : k * n₂ < p) (det_bound_divisibility : (k ^ 2 * n₁ * n₂) ^ 2 ≤ p ^ 3) :
    bounded_matrix_condition_valuation_height_bounds_5 ψ !![((k * n₂ : ℕ) : ℤ), ((((k * n₂ : ℕ) : ZMod p) / ψ 0 0 * ψ 0 1).val : ℤ);
      0, ((k * n₁ : ℕ) : ℤ)] := by
  have h_val_bound_13 : ψ 0 0 ≠ 0 := by
    intro h
    apply hψ
    simp [Matrix.det_fin_two, h, eval_sum_result]
  have hkn0 : ((k * n₂ : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact absurd (Nat.le_of_dvd (by positivity) hdvd) (not_le.2 main_result_q_submodule_and_formal_series)
  refine ⟨?_, ?_, Or.inr ⟨⟨((k * n₂ : ℕ) : ZMod p) / ψ 0 0, ?_⟩, ?_⟩⟩
  · intro h
    have := congrFun (congrFun h 0) 0
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.zero_apply, Int.cast_natCast] at this
    exact hkn0 this
  · rw [Matrix.det_fin_two_of]
    simp only [mul_zero, sub_zero]
    push_cast
    positivity
  · ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.smul_apply, div_mul_cancel₀ _ h_val_bound_13]
    · simp [Matrix.smul_apply]
    · simp [Matrix.smul_apply, eval_sum_result]
    · simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      simp
      field_simp
      linear_combination (k : ZMod p) * h_degree_cond
  · rw [Matrix.det_fin_two_of]
    simp only [mul_zero, sub_zero]
    have : ((k * n₂ : ℕ) : ℤ) * ((k * n₁ : ℕ) : ℤ) = ((k ^ 2 * n₁ * n₂ : ℕ) : ℤ) := by
      push_cast; ring
    rw [this]
    exact_mod_cast det_bound_divisibility

end valuation_height_bounds_4
