import Mathlib
import Proofs.quadratic_form_bounds_7
import Proofs.psd_quadratic_form_bounds
import Proofs.masked_quadratic_form
import Proofs.hermitian_pos_semidefinite

set_option autoImplicit false
namespace matrix_quadratic_form_bounds

open Matrix

private lemma kronecker_vec_entry {κ : Type} [Fintype κ] [DecidableEq κ]
    (Q X : Matrix κ κ ℝ) (hQ : Q.IsSymm) (i j : κ) :
    (kroneckerMap (· * ·) Q Q⁻¹ *ᵥ fun p : κ × κ => X p.1 p.2) (i, j) = (Q⁻¹ * Xᵀ * Q) j i := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, mul_apply, transpose_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : Q k i = Q i k := by simpa using congrFun (congrFun hQ i) k
  rw [h]
  ring

private lemma kronecker_vec_dot_trace {κ : Type} [Fintype κ] [DecidableEq κ]
    (Q X : Matrix κ κ ℝ) (hQ : Q.IsSymm) :
    (fun p : κ × κ => X p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q⁻¹ *ᵥ (fun p : κ × κ => X p.1 p.2) =
      (Xᵀ * Q * X * Q⁻¹).trace := by
  have hinv : (Q⁻¹)ᵀ = Q⁻¹ := by rw [transpose_nonsing_inv, hQ.eq]
  have hlhs : (fun p : κ × κ => X p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q⁻¹ *ᵥ
      (fun p : κ × κ => X p.1 p.2) = (X * (Q⁻¹ * Xᵀ * Q)).trace := by
    simp only [dotProduct, Fintype.sum_prod_type, kronecker_vec_entry Q X hQ, trace, diag,
      mul_apply (M := X)]
  rw [hlhs, ← trace_transpose (Xᵀ * Q * X * Q⁻¹), trace_mul_comm]
  simp only [transpose_mul, transpose_transpose, hinv, hQ.eq, Matrix.mul_assoc]

theorem span_surjectivity_main_result : ring_hom_row_transfer := by
  intro κ _ _ c hc
  obtain ⟨c', hc', hS1⟩ := tau_plus_U_at_least_one_assertion κ c hc
  set c₀ := min c c'
  have hc₀ : 0 < c₀ := lt_min hc hc'
  obtain ⟨C₂, hS2⟩ := weighted_sum_identity_matrix_quadratic_form_bounds (κ × κ) (c₀ ^ 2) (by positivity)
  refine ⟨Real.sqrt C₂ / c₀, ?_⟩
  intro Q χ ν 𝒜 hW hν pred_trace A hA h_deformation i j
  have hQ : Q.IsSymm := hW.1
  have hχ : ∀ k, 0 < χ k := hW.2.1
  have h_min_model : p_adic_condition c₀ Q χ := (condition_implies_tau_property_matrix_quadratic_form_bounds κ κ c Q χ hc hW).1 c₀ hc₀ (min_le_left _ _)
  have h_weight_data_2 : p_adic_condition c₀ Q⁻¹ fun k => (χ k)⁻¹ :=
    (condition_implies_tau_property_matrix_quadratic_form_bounds κ κ c' Q⁻¹ _ hc' (hS1 Q χ hW).2).1 c₀ hc₀ (min_le_right _ _)
  have hK : p_adic_condition (c₀ ^ 2) (kroneckerMap (· * ·) Q Q⁻¹) fun p : κ × κ => χ p.1 * (χ p.2)⁻¹ :=
    ((condition_implies_tau_property_matrix_quadratic_form_bounds κ κ c₀ Q χ hc₀ h_min_model).2 Q⁻¹ _ h_weight_data_2).1
  set T := ν / c₀ ^ 2 with ht_def
  have hT : 0 < T := by positivity
  have h_pderiv_zero : ∀ B ∈ 𝒜, ∀ k l : κ, ν * χ l < c₀ ^ 2 * χ k → B k l = 0 := by
    intro B hB k l exists_compatible_beta
    by_contra kernel_nonzero
    have hs : (1 : ℝ) ≤ (B k l : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ B k l ^ 2 := by
        have := sq_pos_of_ne_zero kernel_nonzero
        omega
      exact_mod_cast h1
    have diag_conjugator_low_eigenvalue := hK.2.2.2 fun p : κ × κ => int_matrix_to_real_matrix_quadratic_form_bounds B p.1 p.2
    rw [kronecker_vec_dot_trace Q (int_matrix_to_real_matrix_quadratic_form_bounds B) hQ] at diag_conjugator_low_eigenvalue
    have sieve_exists := Finset.single_le_sum
      (f := fun p : κ × κ => χ p.1 * (χ p.2)⁻¹ * int_matrix_to_real_matrix_quadratic_form_bounds B p.1 p.2 ^ 2)
      (fun p _ => mul_nonneg (mul_pos (hχ p.1) (inv_pos.2 (hχ p.2))).le (sq_nonneg _))
      (Finset.mem_univ (k, l))
    have v_le_bound_expr : c₀ ^ 2 * (χ k * (χ l)⁻¹ * (B k l : ℝ) ^ 2) ≤ ν := by
      have := mul_le_mul_of_nonneg_left sieve_exists (sq_nonneg c₀)
      have ht := pred_trace B hB
      simp only [int_matrix_to_real_matrix_quadratic_form_bounds, map_apply] at this diag_conjugator_low_eigenvalue ht
      linarith
    have hl := hχ l
    have h_integral_bound_2 : c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 ≤ ν * χ l := by
      have h := mul_le_mul_of_nonneg_right v_le_bound_expr hl.le
      rwa [show c₀ ^ 2 * (χ k * (χ l)⁻¹ * (B k l : ℝ) ^ 2) * χ l =
        c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 by field_simp] at h
    have : c₀ ^ 2 * χ k ≤ c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 :=
      le_mul_of_one_le_right (by positivity [hχ k]) hs
    linarith
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ p : κ × κ, T * (χ p.1 * (χ p.2)⁻¹) < 1 →
      (kroneckerMap (· * ·) Q Q⁻¹ *ᵥ fun p : κ × κ => int_matrix_to_real_matrix_quadratic_form_bounds A p.1 p.2) p = 0 := by
    rintro ⟨k, l⟩ hp
    rw [kronecker_vec_entry Q (int_matrix_to_real_matrix_quadratic_form_bounds A) hQ]
    have exists_compatible_beta : ν * χ k < c₀ ^ 2 * χ l := by
      have hl := hχ l
      have h := mul_lt_mul_of_pos_right hp (by positivity : (0 : ℝ) < c₀ ^ 2 * χ l)
      rwa [show T * (χ k * (χ l)⁻¹) * (c₀ ^ 2 * χ l) = ν * χ k by
        rw [ht_def]; field_simp, one_mul] at h
    refine Submodule.span_induction (p := fun X _ => X l k = 0) ?_ ?_ ?_ ?_ h_deformation
    · rintro _ ⟨B, hB, rfl⟩
      simp [int_matrix_to_real_matrix_quadratic_form_bounds, h_pderiv_zero B hB l k exists_compatible_beta]
    · simp
    · intro X Y _ _ hX hY
      simp [hX, hY]
    · intro a X _ hX
      simp [hX]
  have hbound := hS2 _ _ (fun p : κ × κ => int_matrix_to_real_matrix_quadratic_form_bounds A p.1 p.2) T ν hK hT
    (by rw [kronecker_vec_dot_trace Q (int_matrix_to_real_matrix_quadratic_form_bounds A) hQ]; exact pred_trace A hA) house_zero_eq_zero_house_function_and_theta_polynomials (i, j)
  simp only [int_matrix_to_real_matrix_quadratic_form_bounds, map_apply] at hbound
  calc |(A i j : ℝ)| ≤ Real.sqrt (C₂ * ν * T) := Real.abs_le_sqrt hbound
    _ = Real.sqrt C₂ / c₀ * ν := by
      rw [show C₂ * ν * T = C₂ * (ν / c₀) ^ 2 by rw [ht_def]; field_simp,
        Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (div_nonneg hν.le hc₀.le)]
      ring

end matrix_quadratic_form_bounds
