module

public import Proofs.lipschitz_sieve_bounds
public import Proofs.rational_approx_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A}


private theorem one_point_coord_nonzero {K : Type} [Field K] (s : OnePoint K) : matrix_step_filtration_foundations.scaled_y0 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [matrix_step_filtration_foundations.scaled_y0]
  | coe a => simp [matrix_step_filtration_foundations.scaled_y0]

theorem one_point_cross_product_nonzero {K : Type} [Field K] {s t : OnePoint K} (h : s ≠ t) :
    (matrix_step_filtration_foundations.scaled_y0 s).1 * (matrix_step_filtration_foundations.scaled_y0 t).2 - (matrix_step_filtration_foundations.scaled_y0 s).2 * (matrix_step_filtration_foundations.scaled_y0 t).1 ≠ 0 := by
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => simp [matrix_step_filtration_foundations.scaled_y0]
  | coe a =>
    induction t using OnePoint.rec with
    | infty => simp [matrix_step_filtration_foundations.scaled_y0]
    | coe b =>
      have hab : a ≠ b := fun e => h (by rw [e])
      simpa [matrix_step_filtration_foundations.scaled_y0, sub_eq_zero] using hab

theorem pairwise_coprime_mod_p {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (P : Nat.Primes) (nd : Fin k → OnePoint (algebraic_closure_zmod P))
    (hnd : Function.Injective nd) (height_bound_bilinear : ∀ v, matrix_linear_form_apply (E.parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0) :
    Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ E.parameterized_level_map v 0 0 * E.parameterized_level_map w 0 1 - E.parameterized_level_map v 0 1 * E.parameterized_level_map w 0 0 := by
  intro v w hvw hdvd
  have hc : ((E.parameterized_level_map v 0 0 * E.parameterized_level_map w 0 1 - E.parameterized_level_map v 0 1 * E.parameterized_level_map w 0 0 : ℤ) : algebraic_closure_zmod P) = 0 :=
    (CharP.intCast_eq_zero_iff (algebraic_closure_zmod P) (P : ℕ) _).mpr hdvd
  push_cast at hc
  have differentiability_of_matrix_determinant : ((E.parameterized_level_map v).det : algebraic_closure_zmod P) = 1 := by rw [E.one v]; simp
  rw [Matrix.det_fin_two] at differentiability_of_matrix_determinant
  push_cast at differentiability_of_matrix_determinant
  have hx := height_bound_bilinear v
  have hy := height_bound_bilinear w
  simp only [matrix_linear_form_apply] at hx hy
  set a0 : algebraic_closure_zmod P := (E.parameterized_level_map v 0 0 : algebraic_closure_zmod P)
  set a1 : algebraic_closure_zmod P := (E.parameterized_level_map v 0 1 : algebraic_closure_zmod P)
  set index_three : algebraic_closure_zmod P := (E.parameterized_level_map w 0 0 : algebraic_closure_zmod P)
  set bound_iterated : algebraic_closure_zmod P := (E.parameterized_level_map w 0 1 : algebraic_closure_zmod P)
  set x := matrix_step_filtration_foundations.scaled_y0 (nd v)
  set y := matrix_step_filtration_foundations.scaled_y0 (nd w)
  have hb : index_three ≠ 0 ∨ bound_iterated ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have diagonal_neg_3 : ((E.parameterized_level_map w).det : algebraic_closure_zmod P) = 1 := by rw [E.one w]; simp
    rw [Matrix.det_fin_two] at diagonal_neg_3
    push_cast at diagonal_neg_3
    have : (E.parameterized_level_map w 0 0 : algebraic_closure_zmod P) = 0 := hcon.1
    have : (E.parameterized_level_map w 0 1 : algebraic_closure_zmod P) = 0 := hcon.2
    simp_all
  have hay : a0 * y.1 + a1 * y.2 = 0 := by
    rcases hb with hb | hb
    · have : index_three * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a0 * hy - y.2 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
    · have : bound_iterated * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a1 * hy + y.1 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
  have hD := one_point_cross_product_nonzero (hnd.ne hvw)
  have h0 : a0 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination y.2 * hx - x.2 * hay
  have h1 : a1 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination x.1 * hay - y.1 * hx
  have ha0 : a0 = 0 := (mul_eq_zero.mp h0).resolve_right hD
  have imaginary_part_inequality : a1 = 0 := (mul_eq_zero.mp h1).resolve_right hD
  rw [ha0, imaginary_part_inequality] at differentiability_of_matrix_determinant
  simp at differentiability_of_matrix_determinant

def field_energy_function {k : ℕ} (d : entropy_structure A) (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) : ℝ :=
  2 * E.is_real_vector * (∑ v, d.D (E.z v) + 2000 * E.is_real_vector ^ 2 * Real.log (2 * E.H * E.is_real_vector))

open Classical in
theorem large_sieve_inequality_additive_combinatorics_sieve_2 (hA : d.good_curve_structure 2000) (ω : prime_weight_structure) {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) :
    (∀ (P : Nat.Primes) (nd : Fin k → OnePoint (algebraic_closure_zmod P)), Function.Injective nd →
      (∀ v, matrix_linear_form_apply (E.parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0) → ∀ (z : OnePoint (algebraic_closure_zmod P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.field_map P (E.z v)) → ∀ (s : OnePoint (algebraic_closure_zmod P)) (p : ℚ × ℚ), p ≠ 0 →
        p_adic_norm_formula ((E.h A.mass).box_sum_over_finite_set p) ^ 2 ≤ p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ^ 2) ∧
    ω.weight_exception_sum_bound (2 * field_energy_function d E / ω.Λ) fun P => ∀ nd : Fin k → OnePoint (algebraic_closure_zmod P), Function.Injective nd →
      (∀ v, matrix_linear_form_apply (E.parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0) → ∀ (z : OnePoint (algebraic_closure_zmod P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.field_map P (E.z v)) → ∀ (s : OnePoint (algebraic_closure_zmod P)) (p : ℚ × ℚ), p ≠ 0 →
        p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ p_adic_norm_formula ((E.h A.mass).box_sum_over_finite_set p) ^ 2 + 1 := by
  obtain ⟨energy_minus_max_def, h_approx_sieve, hsum, h_main_bound_2⟩ := hA.goodReduction E
  have key : ∀ (P : Nat.Primes) (nd : Fin k → OnePoint (algebraic_closure_zmod P)), Function.Injective nd →
      (∀ v, matrix_linear_form_apply (E.parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0) → ∀ (z : OnePoint (algebraic_closure_zmod P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.field_map P (E.z v)) → ∀ (s : OnePoint (algebraic_closure_zmod P)) (p : ℚ × ℚ), p ≠ 0 →
        p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ^ 2 = p_adic_norm_formula ((E.h A.mass).box_sum_over_finite_set p) ^ 2 + 2 * energy_minus_max_def P := by
    intro P nd hnd height_bound_bilinear z hz s p hp
    obtain ⟨E', h_k_exists_3⟩ := E.exists_reduction_mod_prime_submodule_elimination_and_entropy_3 P (pairwise_coprime_mod_p E P nd hnd height_bound_bilinear)
    have h1 : limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s = E'.prime_power_vanishing.box_sum_over_finite_set (matrix_step_filtration_foundations.scaled_y0 s) := by
      refine zeta_equals_divisor_eval_general (P : ℕ) (Finset.univ.image nd) z s E' nd ?_ ?_ ?_
      · intro v; simp
      · intro v
        have := height_bound_bilinear v
        simp only [matrix_linear_form_apply] at this
        simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, h_k_exists_3.1 v, matrix_map_int_to_ring, Matrix.map_apply]
        exact this
      · intro v; rw [h_k_exists_3.2.1 v, hz v]
    rw [h1]
    exact (h_main_bound_2 P E' h_k_exists_3).1 p (matrix_step_filtration_foundations.scaled_y0 s) hp (one_point_coord_nonzero s)
  refine ⟨fun P nd hnd height_bound_bilinear z hz s p hp => ?_, ?_⟩
  · rw [key P nd hnd height_bound_bilinear z hz s p hp]
    linarith [h_approx_sieve P]
  · unfold prime_weight_structure.weight_exception_sum_bound
    set F := ω.S.filter fun P => ¬ ∀ nd : Fin k → OnePoint (algebraic_closure_zmod P), Function.Injective nd →
      (∀ v, matrix_linear_form_apply (E.parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0) → ∀ (z : OnePoint (algebraic_closure_zmod P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.field_map P (E.z v)) → ∀ (s : OnePoint (algebraic_closure_zmod P)) (p : ℚ × ℚ), p ≠ 0 →
        p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ p_adic_norm_formula ((E.h A.mass).box_sum_over_finite_set p) ^ 2 + 1 with hF
    have h_det_norm_lower_bound : ∀ P ∈ F, 1 < 2 * energy_minus_max_def P := by
      intro P hP
      rw [hF, Finset.mem_filter] at hP
      by_contra hle
      push_neg at hle
      apply hP.2
      intro nd hnd height_bound_bilinear z hz s p hp
      rw [key P nd hnd height_bound_bilinear z hz s p hp]
      linarith
    have hΛ := ω.h_lambda_positive
    calc ∑ P ∈ F, ω.w P ≤ ∑ P ∈ F, 2 * energy_minus_max_def P * Real.log P / ω.Λ := by
          apply Finset.sum_le_sum
          intro P hP
          have hS : P ∈ ω.S := (Finset.mem_filter.mp (hF ▸ hP)).1
          have hl : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
          calc ω.w P ≤ Real.log P / ω.Λ := ω.schwarz_lemma_with_log_term P hS
            _ ≤ 2 * energy_minus_max_def P * Real.log P / ω.Λ := by
              apply div_le_div_of_nonneg_right _ hΛ.le
              nlinarith [h_det_norm_lower_bound P hP]
      _ = 2 * (∑ P ∈ F, energy_minus_max_def P * Real.log P) / ω.Λ := by
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl; intro P _; ring
      _ ≤ 2 * field_energy_function d E / ω.Λ := by
          apply div_le_div_of_nonneg_right _ hΛ.le
          have := hsum F
          unfold field_energy_function
          linarith


end additive_combinatorics_sieve
