module
public import Proofs.weighted_prime_exception
public import Proofs.eventually_node_condition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem local_distance_bound (w : main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family w.A k) (Q : ℕ) {M : ℝ}
    (m_q_transpose_inv : w.d.local_height_error_bound 2000 E ((Q : ℤ), 1) ≤ M)
    (h_eval_property : ∀ v : Fin k, w.d.local_height_error_bound 2000 E (-((v : ℕ) : ℤ), 1) ≤ M) :
    ω.weight_exception_sum_bound (((k : ℝ) + 1) * (4 * ((E.is_real_vector : ℝ) + 1) * M / ω.Λ)) fun P =>
      ∀ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (w.A.res P).M k, E.matrix_family_local_compat P E' →
        dist (w.A.field_map P ((E.h w.A.mass).box_sum_over_finite_set (imag_det_def ((Q : ℤ), 1))))
            ((E'.h (w.A.res P).mass).box_sum_over_finite_set (((Q : ℤ) : algebraic_closure_zmod P), ((1 : ℤ) : algebraic_closure_zmod P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.A.field_map P ((E.h w.A.mass).box_sum_over_finite_set (imag_det_def (-((v : ℕ) : ℤ), 1))))
            ((E'.h (w.A.res P).mass).box_sum_over_finite_set (((-((v : ℕ) : ℤ) : ℤ) : algebraic_closure_zmod P), ((1 : ℤ) : algebraic_closure_zmod P))) ≤ 1 := by
  classical
  have h_matrix_eq : (0 : ℝ) ≤ (E.is_real_vector : ℝ) := Nat.cast_nonneg _
  set K : ℝ := 1 / (4 * ((E.is_real_vector : ℝ) + 1)) with h_k_def_2
  have abs_norm_pos_4 : 0 < K := by rw [h_k_def_2]; positivity
  let pt : Option (Fin k) → ℤ × ℤ := fun o => match o with
    | none => ((Q : ℤ), 1)
    | some v => (-((v : ℕ) : ℤ), 1)
  have hM : ∀ o, w.d.local_height_error_bound 2000 E (pt o) ≤ M := by
    intro o
    cases o with
    | none => exact m_q_transpose_inv
    | some v => exact h_eval_property v
  have key : ∀ o : Option (Fin k), ω.weight_exception_sum_bound (4 * ((E.is_real_vector : ℝ) + 1) * M / ω.Λ) fun P =>
      ∀ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (w.A.res P).M k, E.matrix_family_local_compat P E' →
        dist (w.A.field_map P ((E.h w.A.mass).box_sum_over_finite_set (imag_det_def (pt o))))
          ((E'.h (w.A.res P).mass).box_sum_over_finite_set (((pt o).1 : algebraic_closure_zmod P), ((pt o).2 : algebraic_closure_zmod P))) ≤ 1 := by
    intro o
    have hcop : IsCoprime (pt o).1 (pt o).2 := by
      cases o <;> exact isCoprime_one_right
    obtain ⟨-, -, err, h_kronecker, h_err_bound, hdist⟩ := w.f_prime_additive.node E (pt o) hcop
    have hB : ∑ P ∈ ω.S, err P * Real.log P ≤ M := (h_err_bound ω.S).trans (hM o)
    have hm := prime_weight_structure.from_weighted_log_bound ω err h_kronecker abs_norm_pos_4 hB
    refine prime_weight_structure.weight_exception_sum_bound.mono ω hm (le_of_eq ?_) ?_
    · rw [h_k_def_2]
      have hΛ : ω.Λ ≠ 0 := ne_of_gt ω.h_lambda_positive
      have h4 : (4 * ((E.is_real_vector : ℝ) + 1)) ≠ 0 := by positivity
      field_simp
    · intro P _ hP E' h_k_exists_3
      have h2 := hdist P E' h_k_exists_3
      have hlt : 4 * (E.is_real_vector : ℝ) * err P < 1 := by
        have h1 : 4 * (E.is_real_vector : ℝ) * err P ≤ 4 * (E.is_real_vector : ℝ) * K :=
          mul_le_mul_of_nonneg_left hP.le (by positivity)
        have h3 : 4 * (E.is_real_vector : ℝ) * K < 1 := by
          rw [h_k_def_2]
          have hpos : (0 : ℝ) < 4 * ((E.is_real_vector : ℝ) + 1) := by positivity
          rw [mul_one_div, div_lt_one hpos]
          linarith
        linarith
      have hd := dist_nonneg (x := w.A.field_map P ((E.h w.A.mass).box_sum_over_finite_set (imag_det_def (pt o))))
        (y := (E'.h (w.A.res P).mass).box_sum_over_finite_set (((pt o).1 : algebraic_closure_zmod P), ((pt o).2 : algebraic_closure_zmod P)))
      nlinarith
  have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_condition_finset_sum ω (Finset.univ : Finset (Option (Fin k)))
    (fun _ => 4 * ((E.is_real_vector : ℝ) + 1) * M / ω.Λ) _ (fun o _ => key o)
  refine prime_weight_structure.weight_exception_sum_bound.mono ω cubic_diophantine_bound_for_helper_fn (le_of_eq ?_) ?_
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_option]
  · intro P _ hP E' h_k_exists_3
    refine ⟨?_, fun v => ?_⟩
    · simpa [pt] using hP none (Finset.mem_univ _) E' h_k_exists_3
    · simpa [pt] using hP (some v) (Finset.mem_univ _) E' h_k_exists_3

end additive_combinatorics_sieve
