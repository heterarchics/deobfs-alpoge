module
public import Proofs.gaussian_theta_transformations_13

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ}

private theorem matrix_entry_in_set (hM : 0 < M) {m : derivation_index_type g M →₀ ℕ}
    (n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ) : exponential_phase_factor n ∈ cyclotomic_subfield M := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : (∑ s, ∑ j, shifted_rational_vector n s j *
        (((index_to_coefficient s.1).2 j : ℕ) : ℚ) / M : ℚ) =
      ((∑ s, ∑ j, (n s j * M + ((index_to_coefficient s.1).1 j : ℕ)) *
        ((index_to_coefficient s.1).2 j : ℕ) : ℤ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [shifted_rational_vector]
    field_simp
  rw [exponential_phase_factor, hq]
  set r : ℤ := ∑ s, ∑ j, (n s j * M + ((index_to_coefficient s.1).1 j : ℕ)) *
    ((index_to_coefficient s.1).2 j : ℕ)
  have trace_bound_condition : Complex.exp (2 * Real.pi * Complex.I * (((r : ℚ) / ((M ^ 2 : ℕ) : ℚ) : ℚ) : ℂ)) =
      root_of_unity_gaussian_theta_transformations M 1 ^ r := by
    rw [root_of_unity_gaussian_theta_transformations, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [trace_bound_condition]
  exact Subfield.zpow_mem _ (Subfield.subset_closure (Set.mem_singleton _)) r

private theorem fiber_of_matrix_map_finite (hM : 0 < M) (m : derivation_index_type g M →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) :
    Set.Finite {n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ | sum_outer_product_matrix n = A} := by
  refine (Set.Finite.pi (t := fun _ : indexed_finite_type_gaussian_theta_transformations m => Set.pi Set.univ
      fun j : Fin g => Set.Icc (-(⌈A j j⌉ + 2)) (⌈A j j⌉ + 2))
    fun _ => Set.Finite.pi fun j => Set.finite_Icc _ _).subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]
  intro s j
  have hsq : shifted_rational_vector n s j * shifted_rational_vector n s j ≤ A j j := by
    rw [← hn, sum_outer_product_matrix, Matrix.sum_apply]
    simp only [Matrix.of_apply]
    exact Finset.single_le_sum (f := fun s => shifted_rational_vector n s j * shifted_rational_vector n s j)
      (fun s _ => mul_self_nonneg _) (Finset.mem_univ s)
  have ha0 : (0 : ℚ) ≤ (((index_to_coefficient s.1).1 j : ℕ) : ℚ) / M := by positivity
  have imaginary_part_inequality : (((index_to_coefficient s.1).1 j : ℕ) : ℚ) / M < 1 := by
    rw [div_lt_one (by exact_mod_cast hM)]
    exact_mod_cast ((index_to_coefficient s.1).1 j).isLt
  have hu : shifted_rational_vector n s j =
      n s j + (((index_to_coefficient s.1).1 j : ℕ) : ℚ) / M := rfl
  have hc := Int.le_ceil (A j j)
  have habs : |shifted_rational_vector n s j| ≤ A j j + 1 := by
    nlinarith [abs_mul_abs_self (shifted_rational_vector n s j), abs_nonneg (shifted_rational_vector n s j),
      sq_nonneg (|shifted_rational_vector n s j| - 1)]
  have h1 := le_abs_self (shifted_rational_vector n s j)
  have h2 := neg_abs_le (shifted_rational_vector n s j)
  constructor
  · have : ((-(⌈A j j⌉ + 2) : ℤ) : ℚ) ≤ n s j := by push_cast; linarith
    exact_mod_cast this
  · have : (n s j : ℚ) ≤ ((⌈A j j⌉ + 2 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this

private theorem symm_of_n {m : derivation_index_type g M →₀ ℕ}
    (n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ) : (sum_outer_product_matrix n).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [sum_outer_product_matrix, Matrix.sum_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem den_mul_M_sq_eq_one (hM : 0 < M) {m : derivation_index_type g M →₀ ℕ}
    (n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ) (j k : Fin g) :
    (((M ^ 2 : ℕ) : ℚ) * sum_outer_product_matrix n j k).den = 1 := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((M ^ 2 : ℕ) : ℚ) * sum_outer_product_matrix n j k =
      ((∑ s, (n s j * M + ((index_to_coefficient s.1).1 j : ℕ)) *
        (n s k * M + ((index_to_coefficient s.1).1 k : ℕ)) : ℤ) : ℚ) := by
    simp only [sum_outer_product_matrix, Matrix.sum_apply, Matrix.of_apply, shifted_rational_vector]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp
  rw [h]
  exact Rat.den_intCast _

private theorem den_mul_M_sq_single_eq_one (hM : 0 < M) {m : derivation_index_type g M →₀ ℕ}
    (n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ) (j : Fin g) :
    (((M ^ 2 : ℕ) : ℚ) * filtered_vector_sum n j).den = 1 := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((M ^ 2 : ℕ) : ℚ) * filtered_vector_sum n j =
      ((∑ s, if index_is_derivative_flag s.1 then
        (M : ℤ) * (n s j * M + ((index_to_coefficient s.1).1 j : ℕ)) else 0 : ℤ) : ℚ) := by
    simp only [filtered_vector_sum, Finset.sum_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · simp only [shifted_rational_vector]
      field_simp
    · simp
  rw [h]
  exact Rat.den_intCast _

theorem main_result_gaussian_theta_transformations_16 (g M : ℕ) : integrality_and_symmetry_property g M := by
  intro hM m A v
  have hfin : Set.Finite {n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ |
      sum_outer_product_matrix n = A ∧ filtered_vector_sum n = v} :=
    (fiber_of_matrix_map_finite hM m A).subset fun n hn => hn.1
  refine ⟨?_, fun kernel_nonzero => ?_⟩
  · have : Finite {n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ //
        sum_outer_product_matrix n = A ∧ filtered_vector_sum n = v} := hfin
    have := Fintype.ofFinite {n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ //
        sum_outer_product_matrix n = A ∧ filtered_vector_sum n = v}
    rw [constrained_tsum_complex, tsum_fintype]
    refine Subfield.sum_mem _ fun n _ => Subfield.mul_mem _ ?_ (matrix_entry_in_set hM n.1)
    exact SubfieldClass.ratCast_mem _ _
  · obtain ⟨⟨n, hA, boolean_component_weight⟩⟩ : Nonempty {n : indexed_finite_type_gaussian_theta_transformations m → Fin g → ℤ //
        sum_outer_product_matrix n = A ∧ filtered_vector_sum n = v} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact kernel_nonzero (by rw [constrained_tsum_complex, tsum_empty])
    subst hA boolean_component_weight
    exact ⟨symm_of_n n, den_mul_M_sq_eq_one hM n,
      den_mul_M_sq_single_eq_one hM n⟩

end bounded_height_framework.gaussian_theta_transformations
