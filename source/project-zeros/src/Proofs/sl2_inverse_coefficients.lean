module

public import Proofs.linear_factor_evaluation

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.sl2_inverse_evaluation

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2 spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.linear_factor_evaluation
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

theorem inverse_sl2_offdiag_neg (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) : g⁻¹ 0 1 = -g 0 1 := by
  rw [Matrix.inv_def, hg, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  simp

theorem inverse_sl2_diag (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) : g⁻¹ 1 1 = g 0 0 := by
  rw [Matrix.inv_def, hg, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  simp

def conjugate_pair_from_embedding (E : h.matrix_family_structure k) (v : Fin k) : L × L :=
  (-algebraMap (𝓞 L) L (E.parameterized_level_map v 0 1), algebraMap (𝓞 L) L (E.parameterized_level_map v 0 0))

theorem toF_product_evaluation_formula (E : h.matrix_family_structure k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (matrix_dim k 1)) :
    (toF (𝔽 := L) (swap_limit E 1) * toF (𝔽 := L) (power_product_matrix E 1)) (v, i) m =
      homogeneous_eval_evaluation_subspace (theta_element E ^ ((matrix_dim k 1 - 1 - m) / k) * X ^ (m : ℕ)) (matrix_dim k 1 - 1) (conjugate_pair_from_embedding E v) := by
  have hk : matrix_dim k 1 - 1 + 1 = matrix_dim k 1 := by have := m.isLt; omega
  rw [toF, toF, ← (Matrix.map_mul (f := algebraMap (𝓞 L) L)), Matrix.map_apply, Matrix.mul_apply, homogeneous_eval_evaluation_subspace, hk,
    ← Fin.sum_univ_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, swap_limit, power_product_matrix, hi, coeff_zero_eq_eval_zero]
  simp only [eval_mul, eval_pow, matrix_step_filtration_foundations.matrix_row_to_poly, eval_add, eval_C, eval_X, mul_zero, zero_add]
  rw [inverse_sl2_offdiag_neg _ (E.one v), inverse_sl2_diag _ (E.one v)]
  have hcoe : ∀ x : 𝓞 L, ((x : 𝓞 L) : L) = algebraMap (𝓞 L) L x := fun _ => rfl
  simp only [conjugate_pair_from_embedding, map_mul, map_pow, map_neg, hcoe]
  ring

theorem toF_product_vanishes_for_small_m (E : h.matrix_family_structure k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (matrix_dim k 1))
    (hm : (m : ℕ) < k) : (toF (𝔽 := L) (swap_limit E 1) * toF (𝔽 := L) (power_product_matrix E 1)) (v, i) m = 0 := by
  rw [toF_product_evaluation_formula E v i hi m]
  have hj : (matrix_dim k 1 - 1 - m) / k = 1 :=
    Nat.div_eq_of_lt_le (by simp only [matrix_dim]; omega) (by simp only [matrix_dim]; omega)
  have e : matrix_dim k 1 - 1 = (Finset.univ : Finset (Fin k)).card + (matrix_dim k 1 - 1 - k) := by
    simp only [Finset.card_univ, Fintype.card_fin, matrix_dim]; omega
  have hd : (X ^ (m : ℕ) : (𝓞 L)[X]).natDegree ≤ matrix_dim k 1 - 1 - k :=
    (natDegree_X_pow_le _).trans (by simp only [matrix_dim]; omega)
  rw [hj, pow_one, e, show theta_element E = ∏ w, (C (E.parameterized_level_map w 0 0) * X + C (E.parameterized_level_map w 0 1)) from rfl,
    product_linear_factors_evaluation _ _ _ _ _ hd]
  rw [Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
  have hcoe : ∀ x : 𝓞 L, ((x : 𝓞 L) : L) = algebraMap (𝓞 L) L x := fun _ => rfl
  simp only [conjugate_pair_from_embedding, hcoe]
  ring

theorem to_f_product_eval_at_high_index (E : h.matrix_family_structure k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (matrix_dim k 1))
    (hm : k ≤ (m : ℕ)) : (toF (𝔽 := L) (swap_limit E 1) * toF (𝔽 := L) (power_product_matrix E 1)) (v, i) m =
      (conjugate_pair_from_embedding E v).1 ^ (m : ℕ) * (conjugate_pair_from_embedding E v).2 ^ (matrix_dim k 1 - 1 - m) := by
  rw [toF_product_evaluation_formula E v i hi m]
  have h_m_lt_card := m.isLt
  have hj : (matrix_dim k 1 - 1 - m) / k = 0 := Nat.div_eq_of_lt (by simp only [matrix_dim] at *; omega)
  rw [hj, pow_zero, one_mul, monomial_evaluation_linear_factor_evaluation _ _ (by omega)]

theorem coefficients_vanish_above_degree (E : h.matrix_family_structure k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) (x : Fin (matrix_dim k 1) → h.W.M.W)
    (hx : ∀ v, ∑ m : Fin (matrix_dim k 1), (if (m : ℕ) < k then (0 : L) else
      (conjugate_pair_from_embedding E v).1 ^ (m : ℕ) * (conjugate_pair_from_embedding E v).2 ^ (matrix_dim k 1 - 1 - m)) • x m = 0)
    (m : Fin (matrix_dim k 1)) (hm : k ≤ (m : ℕ)) : x m = 0 := by
  classical
  have h_m_lt_card : (m : ℕ) < 2 * k := by have := m.isLt; simpa [matrix_dim] using this
  have hc : ∀ v, algebraMap (𝓞 L) L (E.parameterized_level_map v 0 1) ≠ 0 := by
    intro v boolean_component_weight
    apply h₀.2 v
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, E.cast v, toF, Matrix.map_apply, boolean_component_weight, mul_zero, zero_add, mul_one]
  have hb : ∀ v, (conjugate_pair_from_embedding E v).1 ≠ 0 := fun v => neg_ne_zero.2 (hc v)
  have hinj : Function.Injective fun v => (conjugate_pair_from_embedding E v).2 / (conjugate_pair_from_embedding E v).1 := by
    intro v w hvw
    by_contra kernel_nonzero_2
    apply E.reduced_matrix_construction kernel_nonzero_2
    simp only at hvw
    rw [div_eq_div_iff (hb v) (hb w)] at hvw
    simp only [conjugate_pair_from_embedding] at hvw
    simp only [E.cast v, E.cast w, toF, Matrix.map_apply]
    linear_combination -hvw
  rw [← Module.forall_dual_apply_eq_zero_iff L (x m)]
  intro φ
  set N := matrix_dim k 1 - 1 with hN
  let Q : L[X] := ∑ m' : Fin (matrix_dim k 1), C (if (m' : ℕ) < k then 0 else φ (x m')) * X ^ (N - m')
  have hQ : Q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hinj (fun v => ?_) ?_
    · have boolean_component_weight := congrArg φ (hx v)
      rw [map_sum, map_zero] at boolean_component_weight
      simp only [map_smul, smul_eq_mul] at boolean_component_weight
      have h_b_le_n : (conjugate_pair_from_embedding E v).1 ^ N ≠ 0 := pow_ne_zero _ (hb v)
      refine (mul_eq_zero.1 ?_).resolve_left h_b_le_n
      rw [eval_finset_sum, Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun m' _ => ?_) boolean_component_weight
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      split_ifs with h1
      · simp
      · obtain ⟨j, hj⟩ : ∃ j, N = m' + j := ⟨N - m', by have := m'.isLt; simp only [hN, matrix_dim] at *; omega⟩
        have hbv := hb v
        rw [hj, Nat.add_sub_cancel_left, pow_add, div_pow]
        field_simp
    · rw [Fintype.card_fin]
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := k - 1) fun m' _ => ?_) (by omega)
      split_ifs with h1
      · simp
      · exact (natDegree_C_mul_X_pow_le _ _).trans (by have := m'.isLt; simp only [hN, matrix_dim] at *; omega)
  have h_deg : Q.coeff (N - m) = φ (x m) := by
    simp only [Q, finset_sum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single m]
    · rw [if_pos rfl, if_neg (not_lt.2 hm)]
    · intro m' _ kernel_nonzero_2
      rw [if_neg]
      intro heq
      apply kernel_nonzero_2
      ext
      have := m'.isLt
      simp only [hN, matrix_dim] at *
      omega
    · simp
  rw [← h_deg, hQ, coeff_zero]

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.sl2_inverse_evaluation
