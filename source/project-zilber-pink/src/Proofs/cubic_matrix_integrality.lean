import Proofs.diophantine_approximation_bounds_5

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.conjecture_hypothesis_coercions.intertwining_matrix_structure_valuation_embedding_lifting
export almost_complex_lattice_automorphic.conjecture_hypothesis_coercions (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar null_space_span_bound_patching_and_fixed_points structure_ambient_group_axioms theta_function_properties_trace_identities_and_valuation_bounds definable_lattice_transfer quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation submodule_membership_bound_matrix_determinant_diophantine_approximation def_conjecture_hypothesis_coercions_4 bounded_skew_adjoint_approximation height_bound_sum_elim embedding_data_multivariate_system_framework analytic_set_structure nonvanishing_scalar_existence homogeneous_polynomial_division inductive_span_step uniform_span_bound compatible_family_truncated_gauge_approximation linear_independent_span_extension galois_conjugate_height_transfer existence_of_galois_span_family linear_independence_span_bound)
open Matrix Complex
theorem matrix_entry_integrality_from_cubic_relation {m : ℕ} {A : sq_matrix m ℝ} {U : Set (sq_matrix m ℤ)} (h3 : A ^ 3 = -A) (s : A ∈ Submodule.span ℝ (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds '' U))
    (c : ∀ u ∈ U, ∀ u' ∈ U, u * u' = u' * u) {B : ℝ} {d : ℕ} {i j} (h : W.bounded_integral_element_conjecture_hypothesis_coercions B (d * (I * A i j))) (l : (3 ^ m ^ 2 : ℕ) ≤ B) :
    bounded_integral_element_conjecture_hypothesis_coercions B (d * (I * A i j)) := by
  classical
  obtain ⟨T, t1, t2⟩ := trace_nilpotency_bound m ((Int.castRingHom ℂ).mapMatrix '' U) (by
    rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
    rw [← map_mul, ← map_mul, c u a v b])
  obtain ⟨L, l1, -, choice_q_H_pi_bound⟩ := zero_has_bounded_measure.jet_universe_contains_special_set ext h.1.tower_top (T.image fun X => d * X i j) (y := B) (le_trans (Nat.cast_le.2
    (Finset.card_image_le.trans t1)) (by linarith [le_exp_sub_one B])) fun σ _ => by
      let f := (σ.toRingHom.comp ofRealHom).mapMatrix (m := Fin m)
      refine Finset.mem_image.2 ⟨σ I • f A, t2 _ (Submodule.smul_mem _ _ ?_) ?_, by simp [f]⟩
      · refine Submodule.span_induction (p := fun X _ => f X ∈ _) ?_ (by simp) (fun _ _ _ _ a b => map_add f _ _ ▸ add_mem a b)
          (fun t X _ a => ?_) s
        · rintro _ ⟨u, a, rfl⟩
          exact Submodule.subset_span ⟨u, a, Matrix.ext fun i j => by simp [f, matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds]⟩
        · rw [show f (t • X) = σ t • f X from Matrix.ext fun i j => by simp [f]]
          exact Submodule.smul_mem _ _ a
      · rw [smul_pow, ← map_pow, ← map_pow, h3, I_pow_three, map_neg, map_neg, neg_smul_neg]
  exact .of_exists_and_bound h l1 choice_q_H_pi_bound (by linarith [le_exp_sub_one B])
theorem main_existence_bounded_integral (h : matrix_determinant_diophantine_approximation.bounded_skew_adjoint_approximation) : bounded_skew_adjoint_approximation := fun m => by
  obtain ⟨c, h⟩ := h m
  refine ⟨c + 2 * 3 ^ m ^ 2, fun Q A U B q a s u => (h Q A U B q a s u).imp fun d e => ⟨e.1, e.2.1.trans
    (Nat.pow_le_pow_right (by omega) (by omega)), fun i j => ⟨?_, (e.2.2 i j).2⟩⟩⟩
  have l : Real.log 2 ≤ Real.log (B + 2) := Real.log_le_log two_pos (le_add_of_nonneg_left B.cast_nonneg)
  have choice_q_H_pi_bound := Real.log_two_gt_d9
  have c0 : (0 : ℝ) ≤ c * Real.log (B + 2) := mul_nonneg c.cast_nonneg (by linarith)
  have c1 : (3 : ℝ) ^ m ^ 2 ≤ 2 * 3 ^ m ^ 2 * Real.log (B + 2) := by nlinarith [show (0 : ℝ) < 3 ^ m ^ 2 by positivity]
  have c2 : (0 : ℝ) < 3 ^ m ^ 2 := by positivity
  exact matrix_entry_integrality_from_cubic_relation a s (fun v b => (u v b).2.1) (W.matrix_determinant_and_nullspace.mono (e.2.2 i j).1 (by push_cast; linarith)) (by push_cast; linarith)

end almost_complex_lattice_automorphic.conjecture_hypothesis_coercions.intertwining_matrix_structure_valuation_embedding_lifting
