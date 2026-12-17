import Proofs.algebraic_dependence_approx
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
namespace algebraic_dependence_approximation
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel

theorem iter_apply_zero_eq_head {R : Type} (a : R) (x : ℕ → R) : cons_nat a x 0 = a := rfl

theorem iter_apply_succ_eq_prev {R : Type} (a : R) (x : ℕ → R) (n : ℕ) : cons_nat a x (n + 1) = x n := rfl

theorem list_range_map_getD_lt {β : Type} (n i : ℕ) (f : ℕ → β) (d : β) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem list_range_map_getD_ge_default (n i : ℕ) (f : ℕ → signed_nat_list) (hi : ¬i < n) : ((List.range n).map f).getD i [] = [] := by
  simp [List.getD_eq_getElem?_getD, hi]

end algebraic_dependence_approximation
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel algebraic_dependence_approximation

theorem local_ring_membership_condition_holds_valuation_implication_chain_3 : prop_c_alias_implication := by
  intro iterate_satisfies_property drop_prefix_x out E x hs
  classical
  obtain ⟨n, D, matrix_transform_vanishing, R, hD, cone_satisfaction⟩ := support_constraint drop_prefix_x E x hs
  let h := iterate_satisfies_property.code
  let eval_bivariate_bivariate_polynomial_evaluation : ℕ → MvPolynomial ℕ ℤ := fun j => X (2 * j)
  let e1 : MvPolynomial ℕ ℤ := rename (2 * ·) D * X 1 - 1
  let e2 : MvPolynomial ℕ ℤ := rename (2 * ·) D * X 3 ^ (n + 1) +
    ∑ k ∈ Finset.range (n + 1), rename (2 * ·) (matrix_transform_vanishing k) * X 3 ^ k
  let V : ℕ → MvPolynomial ℕ ℤ := interleave_sequences_transcendental_element_existence eval_bivariate_bivariate_polynomial_evaluation fun i => if i < bound_from_constraints E then aeval (cons_nat (X 3) eval_bivariate_bivariate_polynomial_evaluation) (R i) * X 1 else 0
  let eval_one_neg_three_sum_twelve : MvPolynomial ℕ ℤ := ∑ l ∈ Finset.range E.length, (E.getD l []).val V * X (2 * (l + 3) + 1) - 1
  let EB : List signed_nat_list := [choose_evaluation_witness h e1, choose_evaluation_witness h e2, choose_evaluation_witness h eval_one_neg_three_sum_twelve]
  let poly_verify_fn : (ℕ → ℂ) → (ℕ → ℂ) → signed_nat_list → ℂ := fun x' y c =>
    c.val (interleave_sequences_transcendental_element_existence x' fun i => if i < bound_from_constraints E then aeval (cons_nat (y 1) x') (R i) * y 0 else 0)
  have key : ∀ x' y : ℕ → ℂ, (∀ c ∈ EB, c.val (matrix_patch x' y) = 0) ↔
      (aeval x' D * y 0 - 1 = 0 ∧
        aeval x' D * y 1 ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (matrix_transform_vanishing k) * y 1 ^ k = 0 ∧
        ∑ l ∈ Finset.range E.length, poly_verify_fn x' y (E.getD l []) * y (l + 3) - 1 = 0) := by
    intro x' y
    have hdb : ∀ P : MvPolynomial ℕ ℤ, aeval (matrix_patch x' y) (rename (2 * ·) P) = aeval x' P := fun P => by
      have e : (matrix_patch x' y ∘ fun j => 2 * j) = x' := funext fun j => interleave_even_index_polynomial_index_transformations x' y j
      rw [aeval_rename, e]
    have h1 : matrix_patch x' y 1 = y 0 := interleave_odd_index_equals_y x' y 0
    have h3 : matrix_patch x' y 3 = y 1 := interleave_odd_index_equals_y x' y 1
    have hcons : (fun i => aeval (matrix_patch x' y) (cons_nat (X 3) eval_bivariate_bivariate_polynomial_evaluation i)) = cons_nat (y 1) x' := by
      funext s
      cases s with
      | zero => simp only [iter_apply_zero_eq_head, aeval_X, h3]
      | succ s => simp only [iter_apply_succ_eq_prev, eval_bivariate_bivariate_polynomial_evaluation, aeval_X, interleave_even_index_polynomial_index_transformations]
    have hh : ∀ p : MvPolynomial ℕ ℤ, aeval (matrix_patch x' y) (aeval (cons_nat (X 3) eval_bivariate_bivariate_polynomial_evaluation) p) = aeval (cons_nat (y 1) x') p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, hp, aeval_X]
        exact congrArg _ (congrFun hcons i)
    have hV : ∀ t, aeval (matrix_patch x' y) (V t) =
        interleave_sequences_transcendental_element_existence x' (fun i => if i < bound_from_constraints E then aeval (cons_nat (y 1) x') (R i) * y 0 else 0) t := by
      intro t
      simp only [V, interleave_sequences_transcendental_element_existence]
      split_ifs with ht hi
      · simp only [eval_bivariate_bivariate_polynomial_evaluation, aeval_X, interleave_even_index_polynomial_index_transformations]
      · rw [map_mul, aeval_X, h1]
        rw [hh]
      · simp
    have hc : ∀ c : signed_nat_list, aeval (matrix_patch x' y) (c.val V) = poly_verify_fn x' y c := fun c => by
      rw [← ring_hom_preserves_interleave_val (aeval (R := ℤ) (matrix_patch x' y))]
      exact congrArg (fun v => c.val v) (funext hV)
    simp only [EB, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, chosen_witness_evaluates_correctly]
    simp only [e1, e2, eval_one_neg_three_sum_twelve, map_sub, map_add, map_mul, map_pow, map_sum, map_one, aeval_X, hdb, h1, h3,
      interleave_odd_index_equals_y, hc]
  obtain ⟨A, d2, hA, modular_difference_expression_derivative, h_k_g_snd⟩ := out EB x (by
    rintro ⟨y, hy⟩
    obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := (key x y).mp hy
    have hy0 : y 0 = (aeval x D)⁻¹ := by
      exact eq_inv_of_mul_eq_one_right (sub_eq_zero.mp ceiling_quotient_formula)
    have hE := cone_satisfaction (y 1) degree_formula_local_embedding_approximation
    have hz : ∀ l ∈ Finset.range E.length, poly_verify_fn x y (E.getD l []) * y (l + 3) = 0 := by
      intro l hl
      have hmem : E.getD l [] ∈ E := by
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hl)]
        exact List.getElem_mem _
      have := hE _ hmem
      rw [show poly_verify_fn x y (E.getD l []) = 0 from ?_, zero_mul]
      rw [← this, interleave_eq_complex_interleave]
      simp only [poly_verify_fn, hy0, div_eq_mul_inv]
    rw [Finset.sum_eq_zero hz, zero_sub] at unit_shift_lemma
    exact one_ne_zero (neg_eq_zero.mp unit_shift_lemma))
  let second_deriv_contdiff_real : MvPolynomial ℕ ℤ := d2.val X
  have h_val_eq_aeval : ∀ v : ℕ → ℂ, d2.val v = aeval v second_deriv_contdiff_real := fun v => eval_as_aeval_transcendental_element_existence v d2
  refine ⟨A, (List.range (n + 1)).map (fun k => choose_evaluation_witness h (matrix_transform_vanishing k * second_deriv_contdiff_real)),
    (List.range (bound_from_constraints E)).map (fun i => choose_evaluation_witness h (R i * rename Nat.succ second_deriv_contdiff_real)), choose_evaluation_witness h (D * second_deriv_contdiff_real), n, hA, ?_, ?_⟩
  · rw [chosen_witness_evaluates_correctly, map_mul, ← h_val_eq_aeval]
    exact mul_ne_zero hD modular_difference_expression_derivative
  intro x' hA' hd' θ hθ c hc
  rw [chosen_witness_evaluates_correctly, map_mul] at hd'
  have hD' : aeval x' D ≠ 0 := left_ne_zero_of_mul hd'
  have h_norm_bound_26 : aeval x' second_deriv_contdiff_real ≠ 0 := right_ne_zero_of_mul hd'
  have coefficients_realizable_as_mvpolynomials : aeval x' D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (matrix_transform_vanishing k) * θ ^ k = 0 := by
    rw [chosen_witness_evaluates_correctly, map_mul, list_range_map_sum_eq_finset_sum_algebraic_dependence_approximation] at hθ
    have e : ∑ i ∈ Finset.range (n + 1),
        (((List.range (n + 1)).map fun k => choose_evaluation_witness h (matrix_transform_vanishing k * second_deriv_contdiff_real)).getD i []).val x' * θ ^ i =
          aeval x' second_deriv_contdiff_real * ∑ k ∈ Finset.range (n + 1), aeval x' (matrix_transform_vanishing k) * θ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [list_range_map_getD_lt _ _ _ _ (Finset.mem_range.mp hi), chosen_witness_evaluates_correctly, map_mul]
      ring
    rw [e] at hθ
    have : aeval x' second_deriv_contdiff_real * (aeval x' D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (matrix_transform_vanishing k) * θ ^ k) = 0 := by
      rw [← hθ]; ring
    exact (mul_eq_zero.mp this).resolve_left h_norm_bound_26
  have h_sum_elim_eq_2 : (fun i => (((List.range (bound_from_constraints E)).map fun i => choose_evaluation_witness h (R i * rename Nat.succ second_deriv_contdiff_real)).getD i []).val
      (cons_nat θ x') / (choose_evaluation_witness h (D * second_deriv_contdiff_real)).val x') =
        fun i => if i < bound_from_constraints E then aeval (cons_nat θ x') (R i) * (aeval x' D)⁻¹ else 0 := by
    funext i
    by_cases hi : i < bound_from_constraints E
    · simp only [hi, ↓reduceIte]
      rw [list_range_map_getD_lt _ _ _ _ hi, chosen_witness_evaluates_correctly, chosen_witness_evaluates_correctly, map_mul, map_mul, aeval_rename]
      have e : (cons_nat θ x' ∘ Nat.succ) = x' := rfl
      rw [e]
      field_simp
    · simp only [hi, ↓reduceIte]
      rw [list_range_map_getD_ge_default _ _ _ hi]
      simp [signed_nat_list.val]
  rw [h_sum_elim_eq_2]
  by_contra kernel_nonzero
  obtain ⟨l, hl, hlc⟩ := List.mem_iff_getElem.mp hc
  let color_branch_selection : ℂ := c.val (matrix_patch x' fun i => if i < bound_from_constraints E then aeval (cons_nat θ x') (R i) * (aeval x' D)⁻¹ else 0)
  let y : ℕ → ℂ := fun t => if t = 0 then (aeval x' D)⁻¹ else if t = 1 then θ else if t = l + 3 then color_branch_selection⁻¹ else 0
  have hy0 : y 0 = (aeval x' D)⁻¹ := by simp [y]
  have hy1 : y 1 = θ := by simp [y]
  have complex_sign_to_zmod2 : ∀ l', poly_verify_fn x' y (E.getD l' []) = (E.getD l' []).val
      (matrix_patch x' fun i => if i < bound_from_constraints E then aeval (cons_nat θ x') (R i) * (aeval x' D)⁻¹ else 0) := by
    intro l'
    simp only [poly_verify_fn, hy0, hy1, interleave_eq_complex_interleave]
  refine h_k_g_snd x' hA' ?_ ⟨y, (key x' y).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [← h_val_eq_aeval] at h_norm_bound_26
    exact h_norm_bound_26
  · rw [hy0, mul_inv_cancel₀ hD', sub_self]
  · rw [hy1]; exact coefficients_realizable_as_mvpolynomials
  · rw [Finset.sum_eq_single l]
    · rw [complex_sign_to_zmod2, List.getD_eq_getElem _ _ hl, hlc]
      have h_recursion_snd : y (l + 3) = color_branch_selection⁻¹ := by simp [y]
      rw [h_recursion_snd, mul_inv_cancel₀ kernel_nonzero, sub_self]
    · intro l' _ hl'
      have h_recursion_snd : y (l' + 3) = 0 := by simp [y, hl']
      rw [h_recursion_snd, mul_zero]
    · intro hl'
      exact absurd (Finset.mem_range.mpr hl) hl'

end bounded_height_framework.algebraic_independence_bounding
