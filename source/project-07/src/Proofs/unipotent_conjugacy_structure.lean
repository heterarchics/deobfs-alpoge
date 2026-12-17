module
public import Proofs.galois_torsion_weierstrass

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma two_ne_zero_in_zmod_p_for_large_p {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd two_pos h'
  omega

private lemma unipotent_conjugacy_lower_triangular {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {P : Matrix (Fin 2) (Fin 2) (ZMod p)} {ε₁ ε₂ r₁ r₂ n₁ n₂ : ZMod p}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hr : r₁ * n₂ = r₂ * n₁) (hr₁ : r₁ ≠ 0)
    (hP : P.det ≠ 0) (h : ε₁ • (P * !![1, r₁; 0, 1]) = ε₂ • (!![1, r₂; 0, 1] * P)) :
    P 1 0 = 0 ∧ P 0 0 * n₁ = P 1 1 * n₂ := by
  have h2 := two_ne_zero_in_zmod_p_for_large_p hp
  have block_matrix_product_first_entry := congrFun (congrFun h 0) 0
  have h_upper_unipotent_apply := congrFun (congrFun h 0) 1
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := congrFun (congrFun h 1) 0
  have h_block_one := congrFun (congrFun h 1) 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at block_matrix_product_first_entry h_upper_unipotent_apply frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant h_block_one
  rw [Matrix.det_fin_two] at hP
  have T_r_determine_point : ε₂ = ε₁ → ε₁ ≠ 0 → P 1 0 = 0 ∧ P 0 0 * n₁ = P 1 1 * n₂ := by
    intro h_eps_sq_eq_one hε0
    rw [h_eps_sq_eq_one] at h_upper_unipotent_apply h_block_one
    have eval_sum_result : P 1 0 = 0 := by
      have : ε₁ * (P 1 0 * r₁) = 0 := by linear_combination h_block_one
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hε0
      · exact (mul_eq_zero.1 h).resolve_right hr₁
    refine ⟨eval_sum_result, ?_⟩
    have k : ε₁ * (P 0 0 * r₁ - r₂ * P 1 1) = 0 := by linear_combination h_upper_unipotent_apply
    have k' : P 0 0 * r₁ = r₂ * P 1 1 := by
      have := (mul_eq_zero.1 k).resolve_left hε0
      linear_combination this
    apply mul_left_cancel₀ hr₁
    linear_combination n₁ * k' - P 1 1 * hr
  have H_dominates_image : ε₂ = -ε₁ → ε₁ * ε₁ = 1 → False := by
    intro h_eps_sq_eq_one hsq
    rw [h_eps_sq_eq_one] at block_matrix_product_first_entry frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant h_block_one
    have h_ackermann_bound : P 1 0 = 0 := by
      have : 2 * P 1 0 = 0 := by linear_combination ε₁ * frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant - 2 * P 1 0 * hsq
      exact (mul_eq_zero.1 this).resolve_left h2
    have h_gcd_dvd : P 0 0 = 0 := by
      have : 2 * P 0 0 = 0 := by linear_combination ε₁ * block_matrix_product_first_entry - 2 * P 0 0 * hsq - ε₁ * ε₁ * r₂ * h_ackermann_bound
      exact (mul_eq_zero.1 this).resolve_left h2
    have a_pow_le_a_pow : P 1 1 = 0 := by
      have : 2 * P 1 1 = 0 := by linear_combination ε₁ * h_block_one - 2 * P 1 1 * hsq - ε₁ * ε₁ * r₁ * h_ackermann_bound
      exact (mul_eq_zero.1 this).resolve_left h2
    apply hP
    rw [h_gcd_dvd, h_ackermann_bound, a_pow_le_a_pow]
    ring
  rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
  · exact T_r_determine_point rfl one_ne_zero
  · exact (H_dominates_image rfl (by ring)).elim
  · exact (H_dominates_image (by ring) (by ring)).elim
  · exact T_r_determine_point rfl (neg_ne_zero.2 one_ne_zero)

private lemma unipotent_conjugacy_diag_equal {p : ℕ} [Fact p.Prime]
    {A : Matrix (Fin 2) (Fin 2) (ZMod p)} {ε r c : ZMod p} (hε : ε ≠ 0) (hr : r ≠ 0)
    (h : (ε • !![1, r; 0, 1]) * A = c • (A * (ε • !![1, r; 0, 1]))) :
    A 1 0 = 0 ∧ A 0 0 = A 1 1 := by
  have block_matrix_product_first_entry := congrFun (congrFun h 0) 0
  have h_upper_unipotent_apply := congrFun (congrFun h 0) 1
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := congrFun (congrFun h 1) 0
  have h_block_one := congrFun (congrFun h 1) 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at block_matrix_product_first_entry h_upper_unipotent_apply frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant h_block_one
  have pair_product_none_none_is_one : A 0 0 + r * A 1 0 = c * A 0 0 := mul_left_cancel₀ hε (by linear_combination block_matrix_product_first_entry)
  have field_element_is_zero_or_one : A 0 1 + r * A 1 1 = c * (A 0 0 * r + A 0 1) :=
    mul_left_cancel₀ hε (by linear_combination h_upper_unipotent_apply)
  have pair_product_some_none_is_coord : A 1 0 = c * A 1 0 := mul_left_cancel₀ hε (by linear_combination frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant)
  have h_coeff_eq_3 : A 1 1 = c * (A 1 0 * r + A 1 1) := mul_left_cancel₀ hε (by linear_combination h_block_one)
  by_cases hc : c = 1
  · subst hc
    have h_ackermann_bound : A 1 0 = 0 := by
      have : r * A 1 0 = 0 := by linear_combination pair_product_none_none_is_one
      exact (mul_eq_zero.1 this).resolve_left hr
    refine ⟨h_ackermann_bound, ?_⟩
    have : r * (A 0 0 - A 1 1) = 0 := by linear_combination -field_element_is_zero_or_one
    linear_combination (mul_eq_zero.1 this).resolve_left hr
  · have hc' : c - 1 ≠ 0 := sub_ne_zero.2 hc
    have h_ackermann_bound : A 1 0 = 0 := by
      have : (c - 1) * A 1 0 = 0 := by linear_combination -pair_product_some_none_is_coord
      exact (mul_eq_zero.1 this).resolve_left hc'
    have h_gcd_dvd : A 0 0 = 0 := by
      have : (c - 1) * A 0 0 = 0 := by linear_combination -pair_product_none_none_is_one + r * h_ackermann_bound
      exact (mul_eq_zero.1 this).resolve_left hc'
    have a_pow_le_a_pow : A 1 1 = 0 := by
      have : (c - 1) * A 1 1 = 0 := by linear_combination -h_coeff_eq_3 - c * r * h_ackermann_bound
      exact (mul_eq_zero.1 this).resolve_left hc'
    exact ⟨h_ackermann_bound, h_gcd_dvd.trans a_pow_le_a_pow.symm⟩

theorem conjugated_unipotent_intertwiner_structure {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {ψ M₁ M₂ g₁ g₂ : Matrix (Fin 2) (Fin 2) (ZMod p)} {ε₁ ε₂ r₁ r₂ n₁ n₂ : ZMod p}
    (hg₁ : g₁.det = 1) (hg₂ : g₂.det = 1) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hM₁ : M₁ = ε₁ • (g₁ * !![1, r₁; 0, 1] * g₁⁻¹))
    (hM₂ : M₂ = ε₂ • (g₂ * !![1, r₂; 0, 1] * g₂⁻¹))
    (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hr : r₁ * n₂ = r₂ * n₁) (hr₁ : r₁ ≠ 0) (hψ : ψ.det ≠ 0)
    (hc : matrix_intertwining_or_commuting ψ M₁ M₂) :
    (g₂⁻¹ * ψ * g₁) 1 0 = 0 ∧ (g₂⁻¹ * ψ * g₁) 0 0 * n₁ = (g₂⁻¹ * ψ * g₁) 1 1 * n₂ := by
  have hu₁ : IsUnit g₁.det := by rw [hg₁]; exact isUnit_one
  have hu₂ : IsUnit g₂.det := by rw [hg₂]; exact isUnit_one
  have conj : ∀ X : Matrix (Fin 2) (Fin 2) (ZMod p), X * M₁ = M₂ * X →
      ε₁ • ((g₂⁻¹ * X * g₁) * !![1, r₁; 0, 1]) = ε₂ • (!![1, r₂; 0, 1] * (g₂⁻¹ * X * g₁)) := by
    intro X hX
    have := congrArg (fun Y => g₂⁻¹ * Y * g₁) hX
    simp only [hM₁, hM₂, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu₁, Matrix.nonsing_inv_mul_cancel_left _ _ hu₂,
      Matrix.mul_one] at this ⊢
    exact this
  have det_bound_divisibility : ∀ X : Matrix (Fin 2) (Fin 2) (ZMod p), (g₂⁻¹ * X * g₁).det = X.det := by
    intro X
    have h₂ := Matrix.det_nonsing_inv_mul_det g₂ hu₂
    rw [hg₂, mul_one] at h₂
    rw [Matrix.det_mul, Matrix.det_mul, hg₁, h₂, mul_one, one_mul]
  rcases hc with h₁ | ⟨m_le_m_sq, c, hc⟩
  · exact unipotent_conjugacy_lower_triangular hp hε₁ hε₂ hr hr₁ (by rw [det_bound_divisibility]; exact hψ) (conj ψ h₁)
  have hH := unipotent_conjugacy_lower_triangular hp hε₁ hε₂ hr hr₁
    (by rw [det_bound_divisibility, Matrix.det_one]; exact one_ne_zero)
    (conj 1 (by rw [Matrix.one_mul, Matrix.mul_one, m_le_m_sq]))
  have hε0 : ε₁ ≠ 0 := by
    rcases hε₁ with rfl | rfl
    · exact one_ne_zero
    · exact neg_ne_zero.2 one_ne_zero
  have hL : g₁⁻¹ * (M₁ * ((2 : ZMod p) • ψ - ψ.trace • 1)) * g₁ =
      (ε₁ • !![1, r₁; 0, 1]) * ((2 : ZMod p) • (g₁⁻¹ * ψ * g₁) - ψ.trace • 1) := by
    rw [hM₁]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.mul_one, Matrix.nonsing_inv_mul _ hu₁,
      Matrix.nonsing_inv_mul_cancel_left _ _ hu₁]
  have hR : g₁⁻¹ * (c • (((2 : ZMod p) • ψ - ψ.trace • 1) * M₁)) * g₁ =
      c • (((2 : ZMod p) • (g₁⁻¹ * ψ * g₁) - ψ.trace • 1) * (ε₁ • !![1, r₁; 0, 1])) := by
    rw [hM₁]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.mul_one, Matrix.one_mul, Matrix.nonsing_inv_mul _ hu₁,
      Matrix.nonsing_inv_mul_cancel_left _ _ hu₁]
  have hQ := unipotent_conjugacy_diag_equal hε0 hr₁ (by rw [← hL, ← hR, hc])
  have hPQ : g₂⁻¹ * ψ * g₁ = (g₂⁻¹ * 1 * g₁) * (g₁⁻¹ * ψ * g₁) := by
    simp only [Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hu₁]
  have h2 := two_ne_zero_in_zmod_p_for_large_p hp
  generalize g₁⁻¹ * ψ * g₁ = Q at hQ hPQ
  generalize g₂⁻¹ * 1 * g₁ = H at hH hPQ
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, sub_zero, mul_one] at hQ
  have h_recurrence_step : Q 1 0 = 0 := (mul_eq_zero.1 hQ.1).resolve_left h2
  have weighted_matrix_sum : Q 0 0 = Q 1 1 := mul_left_cancel₀ h2 (by linear_combination hQ.2)
  rw [hPQ]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · linear_combination Q 0 0 * hH.1 + H 1 1 * h_recurrence_step
  · linear_combination Q 0 0 * hH.2 + H 0 1 * n₁ * h_recurrence_step - Q 0 1 * n₂ * hH.1 + H 1 1 * n₂ * weighted_matrix_sum

end valuation_height_bounds_4
