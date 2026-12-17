import Proofs.fiber_degree_bound_chain

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace orthogonal_branch_evaluation

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem witt_poly_two_element_property {A : Type} (t : witt_vector_over_Zp p) {w : Matrix Bool A (witt_vector_over_Zp p)} (hw : matrix_factorization_of_submodule w) :
    matrix_factorization_of_submodule (matrix_row_swap t w) := by
  unfold matrix_factorization_of_submodule at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ α l, (matrix_row_swap t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
    intro α l
    cases α <;> simp [matrix_row_swap, matrix_sum_elim_construction, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
  have unique_solution_bound := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have hl := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hl ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hl ⊢
    linear_combination hl)
  intro α
  have h0 := unique_solution_bound false
  have h1 := unique_solution_bound true
  cases α
  · simpa using h0
  · simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, zero_mul, add_zero] at h1
    exact h1

theorem indicator_false_case_value {n : ℕ} (j : Fin n) (l : ℕ) :
    tag_of (fun i => indicator_pair_function j (false, i)) l = if l ≤ (j : ℕ) then 1 else 0 := by
  unfold tag_of indicator_pair_function
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem indicator_true_case_value {n : ℕ} (j : Fin n) (l : ℕ) :
    tag_of (fun i => indicator_pair_function j (true, i)) l = if l + 1 ≤ (j : ℕ) then 1 else 0 := by
  unfold tag_of indicator_pair_function
  simp only [↓reduceIte]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
    simp [hj]
  · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [show (i₀ : ℕ) = (j : ℕ) - 1 from rfl]
      split_ifs <;> first | rfl | omega
    · have kernel_nonzero : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
      simp [kernel_nonzero]

theorem orthogonality_of_branches {n : ℕ} (j : Fin n) :
    interleave_condition (fun i => indicator_pair_function j (false, i)) fun i => indicator_pair_function j (true, i) := by
  intro l
  rw [indicator_false_case_value, indicator_false_case_value, indicator_true_case_value]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp

theorem difference_of_evaluations_equals_kappa {n : ℕ} (j : Fin n) (κ : ℝ) :
    measure_minkowski_constructions.lift_sum_formula n κ (fun i => indicator_pair_function j (false, i)) - measure_minkowski_constructions.lift_sum_formula n κ (fun i => indicator_pair_function j (true, i)) = κ := by
  have hX : measure_minkowski_constructions.lift_sum_formula n κ (fun i => indicator_pair_function j (false, i)) = ((j : ℕ) + 1) * κ := by
    unfold measure_minkowski_constructions.lift_sum_formula indicator_pair_function
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hY : measure_minkowski_constructions.lift_sum_formula n κ (fun i => indicator_pair_function j (true, i)) = (j : ℕ) * κ := by
    unfold measure_minkowski_constructions.lift_sum_formula indicator_pair_function
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
      simp [hj]
    · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
      · have e : (i₀ : ℕ) + 1 = j := by simp only [i₀]; omega
        simp only [e, ↓reduceIte, NNReal.coe_one, one_mul]
        rw [← e]; push_cast; ring
      · have kernel_nonzero : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
        simp [kernel_nonzero]
  rw [hX, hY]; ring

theorem independence_of_matrix_choice_orthogonal_branch_evaluation {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {ξ : encoding_function_type W n} {κ : ℝ}
    (hR : encoding_properties ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] (Z : A → saturation_set → ZMod (p ^ n))
    {w w' : Matrix Bool A (witt_vector_over_Zp p)} (j : Fin n) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) (hw : matrix_factorization_of_submodule w) (hw' : matrix_factorization_of_submodule w') :
    p_adic_norm_formula (ξ Z w (indicator_pair_function j)) = p_adic_norm_formula (ξ Z w' (indicator_pair_function j)) := by
  have h := hR.gram Z w (indicator_pair_function j) (indicator_pair_function j) one_point_weighted_sum_probabilistic_independence_bounds hw
  have h' := hR.gram Z w' (indicator_pair_function j) (indicator_pair_function j) one_point_weighted_sum_probabilistic_independence_bounds hw'
  rw [inner_product_identities.norm_sq_eq_sq_norm] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (inner_product_identities.norm_nonneg_normed_cone_structure_3 _) (inner_product_identities.norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 h

theorem dist_scaled_unit_scalar {X : Type*} [MetricSpace X] [normed_smul_metric_space X] {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * p_adic_norm_formula x := by
  have h := normed_smul_metric_space.dist_smul_eq c 1 x
  rw [one_smul] at h
  rw [h, normed_smul_metric_space.p_adic_norm_formula, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end orthogonal_branch_evaluation

open orthogonal_branch_evaluation in
theorem main_result_fiber_degree_bound_chain : orthogonal_branch_evaluation := by
  intro p _ _ W n ζ ξ κ hR hC A _ _ Z w j k N c s one_point_weighted_sum_probabilistic_independence_bounds hw hN hs hc
  have inj : Function.Injective (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all
  have law := hC Z w (indicator_pair_function j) (fun _ : Unit => false) (fun _ => true) k N
    (fun v => c v • ξ Z (matrix_row_swap (N v : witt_vector_over_Zp p) w) (indicator_pair_function j)) s one_point_weighted_sum_probabilistic_independence_bounds hw inj
    (fun _ => orthogonality_of_branches j) hN hs
  have dual_property_10 : ∀ t : witt_vector_over_Zp p, p_adic_norm_formula (ξ Z (matrix_row_swap t w) (indicator_pair_function j)) = p_adic_norm_formula (ξ Z w (indicator_pair_function j)) :=
    fun t => independence_of_matrix_choice_orthogonal_branch_evaluation hR Z j one_point_weighted_sum_probabilistic_independence_bounds (witt_poly_two_element_property t hw) hw
  refine le_trans (le_of_eq ?_) law
  simp only [Fintype.sum_unique, difference_of_evaluations_equals_kappa]
  change _ = ∑ v, p_adic_norm_formula (ξ Z w (indicator_pair_function j)) * (p_adic_norm_formula (ξ Z w (indicator_pair_function j)) -
    dist (c v • ξ Z (matrix_row_swap (N v : witt_vector_over_Zp p) w) (indicator_pair_function j)) (ξ Z (matrix_row_swap (N v : witt_vector_over_Zp p) w) (indicator_pair_function j))) - κ
  simp only [dist_scaled_unit_scalar (hc _), dual_property_10, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
