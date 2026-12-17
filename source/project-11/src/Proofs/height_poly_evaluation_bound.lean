import Proofs.uniform_height_bound
import Proofs.empty_module_4
import Proofs.number_field_height_bounds_2

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.witt_vector_poly_eval.bounded_model_framework
open bounded_height_framework entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial _root_.NumberField Module _root_.diophantine_approximation_height_bounds
  Height V V.algebraic_independence_bounding
open Fintype (card)

section measure_minkowski_constructions
variable {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}

private theorem height_nonneg_height_bounds_and_ax_schwarz_zilber (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_of_power_bound_height_bounds_poly_eval (x : F) (m : ℕ) : ht (x ^ m) ≤ m * ht x := by
  induction m with
  | zero => simp [diophantine_approximation_height_bounds.ht]
  | succ m ih =>
    rw [pow_succ]
    have := approximation_teichmuller.number_field_p_adic_transfer.ht_mul_le_height_bound_existence (x ^ m) x
    push_cast
    linarith

private theorem height_of_sum_bound {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (Real.log 2 + ht (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [approximation_teichmuller.number_field_p_adic_transfer.height_zero_height_bound_transcendence]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := approximation_teichmuller.number_field_p_adic_transfer.ht_add_le_height_bound_existence (y a) (∑ i ∈ s, y i)
    linarith

private theorem height_of_mv_poly_evaluation_bound (hQ : bounded_height_framework.V.algebraic_independence_bounding.single_element_height_bound_height_bound_main_2 G) {γ ι : Type} [Fintype γ]
    [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : main_estimates_and_descent g P) (c : γ → F) (x : ι → F) :
    ht (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x P) ≤ G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) := by
  have h1 : main_estimates_and_descent g (1 : MvPolynomial (γ ⊕ ι) ℤ) := ⟨by simp, by simp [Nat.one_le_two_pow]⟩
  have h := hQ g F (γ ⊕ ι) (Sum.elim c x) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x P) ⟨P, 1, hP, h1, by simp, by
    rw [map_one, one_mul]; rfl⟩
  simpa [Fintype.sum_sum_type] using h

private theorem height_of_composed_poly_evaluation_bound (hQ : bounded_height_framework.V.algebraic_independence_bounding.single_element_height_bound_height_bound_main_2 G) {γ ι : Type} [Fintype γ]
    [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : bounded_univariate_poly_of_mv g P) (c : γ → F) (x : ι → F)
    (ϑ : F) : ht (polynomial_eval_via_hom c x ϑ P) ≤
      (g + 1) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
  unfold polynomial_eval_via_hom
  rw [Polynomial.eval₂_eq_sum_range]
  refine (height_of_sum_bound _ _).trans ?_
  have h_threshold_pos := height_nonneg_height_bounds_and_ax_schwarz_zilber ϑ
  have hS : 0 ≤ ∑ j, ht (c j) + ∑ l, ht (x l) :=
    add_nonneg (Finset.sum_nonneg fun j _ => height_nonneg_height_bounds_and_ax_schwarz_zilber _)
        (Finset.sum_nonneg fun l _ => height_nonneg_height_bounds_and_ax_schwarz_zilber _)
  have nonvanishing_log_representation : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : 0 ≤ Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ := by
    positivity
  calc ∑ i ∈ Finset.range (P.natDegree + 1),
        (Real.log 2 + ht (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (P.coeff i) * ϑ ^ i))
      ≤ ∑ _i ∈ Finset.range (P.natDegree + 1),
          (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := approximation_teichmuller.number_field_p_adic_transfer.ht_mul_le_height_bound_existence (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (P.coeff i)) (ϑ ^ i)
        have h2 := height_of_mv_poly_evaluation_bound hQ (hP.2 i) c x
        have h3 := height_of_power_bound_height_bounds_poly_eval ϑ i
        have hi' : (i : ℝ) ≤ g := by
          have := Finset.mem_range.1 hi
          have := hP.1
          exact_mod_cast (by omega : i ≤ g)
        have h4 : (i : ℝ) * ht ϑ ≤ g * ht ϑ := mul_le_mul_of_nonneg_right hi' h_threshold_pos
        linarith
    _ = (P.natDegree + 1 : ℕ) * (Real.log 2 + G g *
        (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        have := hP.1
        push_cast
        exact_mod_cast (by omega : P.natDegree + 1 ≤ g + 1)

end measure_minkowski_constructions

def height_ratio_coefficient (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (1 + g + g * g) + g * g) + G g * (1 + g + g * g)

theorem height_of_ratio_bound {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}
    (hQ : bounded_height_framework.V.algebraic_independence_bounding.single_element_height_bound_height_bound_main_2 G)
    {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ} {D : MvPolynomial (γ ⊕ ι) ℤ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hD : main_estimates_and_descent g D) (hP : bounded_univariate_poly_of_mv g P)
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (c : γ → F) (x : ι → F) (ϑ : F) (J : ℝ) (left_kernel_of_one_minus_eps : 1 ≤ J)
    (hc : ∀ j, ht (c j) ≤ J) (hx : ∀ l, ht (x l) ≤ g * J) (h_threshold_pos : ht ϑ ≤ g * J) :
    ht (polynomial_eval_via_hom c x ϑ P / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x D) ≤ height_ratio_coefficient G g * J := by
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hγ' : (card γ : ℝ) ≤ g := by exact_mod_cast hγ
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hSc : ∑ j, ht (c j) ≤ g * J := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * J := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * J := mul_le_mul_of_nonneg_right hγ' j_squared_eq_neg_one
  have filtered_set : ∑ l, ht (x l) ≤ g * (g * J) := by
    calc ∑ l, ht (x l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hx l
      _ = card ι * (g * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * J) := mul_le_mul_of_nonneg_right hι' (by positivity)
  have hA : 1 + (∑ j, ht (c j) + ∑ l, ht (x l)) ≤ (1 + g + g * g) * J := by nlinarith
  have h_min_spec : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have h_ga_le_as := mul_le_mul_of_nonneg_left hA h_min_spec
  have hD' := height_of_mv_poly_evaluation_bound hQ hD c x
  have hR := height_of_composed_poly_evaluation_bound hQ hP c x ϑ
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_mul_le : (g : ℝ) * ht ϑ ≤ g * (g * J) := mul_le_mul_of_nonneg_left h_threshold_pos hg0
  have opaque_X_property_from_group_data : Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ ≤
      (1 + G g * (1 + g + g * g) + g * g) * J := by nlinarith
  have hR' :
      ht (polynomial_eval_via_hom c x ϑ P) ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) :=
    hR.trans (mul_le_mul_of_nonneg_left opaque_X_property_from_group_data (by positivity))
  calc ht (polynomial_eval_via_hom c x ϑ P / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x D)
        ≤ ht (polynomial_eval_via_hom c x ϑ P) + ht (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x D) :=
        approximation_teichmuller.number_field_p_adic_transfer.height_div_le_add_height_function_properties _ _
    _ ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) + G g * ((1 + g + g * g) * J) :=
        add_le_add hR' (hD'.trans h_ga_le_as)
    _ = height_ratio_coefficient G g * J := by unfold height_ratio_coefficient; push_cast; ring

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.witt_vector_poly_eval.bounded_model_framework
