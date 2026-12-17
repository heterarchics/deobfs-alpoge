module
public import Proofs.theta_series_construction

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

variable {g M : ℕ}

private lemma diag_eq_sum_squares {m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ}
    (n : indexed_sigma_type m → Fin g → ℤ) (j : Fin g) :
    outer_product_matrix_gaussian_theta_transformations n j j = ∑ s, rational_vector_from_integer n s j ^ 2 := by
  simp [outer_product_matrix_gaussian_theta_transformations, Matrix.sum_apply, sq]

private lemma square_le_diag_sum {m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ}
    (n : indexed_sigma_type m → Fin g → ℤ) (s : indexed_sigma_type m) (j : Fin g) :
    rational_vector_from_integer n s j ^ 2 ≤ ∑ i, outer_product_matrix_gaussian_theta_transformations n i i := by
  have diag_nonneg : ∀ i, 0 ≤ outer_product_matrix_gaussian_theta_transformations n i i := fun i => by
    rw [diag_eq_sum_squares]
    exact Finset.sum_nonneg fun t _ => sq_nonneg _
  calc rational_vector_from_integer n s j ^ 2 ≤ ∑ t, rational_vector_from_integer n t j ^ 2 :=
        Finset.single_le_sum (f := fun t => rational_vector_from_integer n t j ^ 2)
          (fun t _ => sq_nonneg _) (Finset.mem_univ s)
    _ = outer_product_matrix_gaussian_theta_transformations n j j := (diag_eq_sum_squares n j).symm
    _ ≤ ∑ i, outer_product_matrix_gaussian_theta_transformations n i i :=
        Finset.single_le_sum (f := fun i => outer_product_matrix_gaussian_theta_transformations n i i)
          (fun i _ => diag_nonneg i) (Finset.mem_univ j)

private lemma abs_le_max_one_rational {x T : ℚ} (h : x ^ 2 ≤ T) : |x| ≤ max 1 T := by
  rcases le_or_gt |x| 1 with hx | hx
  · exact hx.trans (le_max_left _ _)
  · have : |x| ≤ x ^ 2 := by
      rw [← sq_abs, sq]
      nlinarith [abs_nonneg x]
    exact (this.trans h).trans (le_max_right _ _)

private lemma abs_n_le_abs_component_plus_one {m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ} (hM : 0 < M)
    (n : indexed_sigma_type m → Fin g → ℤ) (s : indexed_sigma_type m) (j : Fin g) :
    |(n s j : ℚ)| ≤ |rational_vector_from_integer n s j| + 1 := by
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  set a : ℚ := (((sigma_fst_extract s).1 j : ℕ) : ℚ) with ha
  have ha0 : 0 ≤ a / M := div_nonneg (by positivity) hM'.le
  have imaginary_part_inequality : a / M < 1 := by
    rw [div_lt_one hM', ha]
    exact_mod_cast ((sigma_fst_extract s).1 j).isLt
  have hu : rational_vector_from_integer n s j = (n s j : ℚ) + a / M := rfl
  rw [abs_le]
  constructor
  · have := neg_abs_le (rational_vector_from_integer n s j)
    linarith
  · have := le_abs_self (rational_vector_from_integer n s j)
    linarith

theorem main_result_gaussian_theta_transformations_17 : finite_solution_set_gaussian_theta_transformations g M := by
  intro hM m A
  set T : ℚ := ∑ i, A i i
  set B : ℤ := ⌈max 1 T⌉ + 1
  refine (Set.Finite.pi (t := fun _ : indexed_sigma_type m => Set.pi Set.univ
    fun _ : Fin g => Set.Icc (-B) B) fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset ?_
  intro n hn
  replace hn : outer_product_matrix_gaussian_theta_transformations n = A := hn
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro s j
  have hsq : rational_vector_from_integer n s j ^ 2 ≤ T := by
    have := square_le_diag_sum n s j
    rwa [hn] at this
  have h1 := abs_le_max_one_rational hsq
  have h2 := abs_n_le_abs_component_plus_one hM n s j
  have h3 : |(n s j : ℚ)| ≤ (B : ℚ) := by
    have := Int.le_ceil (max 1 T)
    push_cast [B]
    linarith
  have h4 : |n s j| ≤ B := by exact_mod_cast h3
  exact abs_le.mp h4

end bounded_height_framework_2.gaussian_theta_transformations
