module
public import Proofs.theta_series_construction

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ}

private lemma scaled_entry_decomposition (hM : 0 < M) {m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ}
    (n : indexed_sigma_type m → Fin g → ℤ) (s : indexed_sigma_type m) (j : Fin g) :
    (M : ℚ) * rational_vector_from_integer n s j =
      (((M : ℤ) * n s j + (((sigma_fst_extract s).1 j : ℕ) : ℤ) : ℤ) : ℚ) := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [rational_vector_from_integer]
  push_cast
  field_simp

private lemma as_power_formula (hM : 0 < M) {m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ}
    (n : indexed_sigma_type m → Fin g → ℤ) :
    complex_exponential_phase n = root_of_unity_gaussian_theta_transformations M 1 ^ (∑ s, ∑ j,
      ((M : ℤ) * n s j + (((sigma_fst_extract s).1 j : ℕ) : ℤ)) *
        (((sigma_fst_extract s).2 j : ℕ) : ℤ)) := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : (∑ s, ∑ j, rational_vector_from_integer n s j * (((sigma_fst_extract s).2 j : ℕ) : ℚ) / M : ℚ) =
      ((∑ s, ∑ j, ((M : ℤ) * n s j + (((sigma_fst_extract s).1 j : ℕ) : ℤ)) *
        (((sigma_fst_extract s).2 j : ℕ) : ℤ) : ℤ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
    rw [eq_div_iff (by positivity), Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := scaled_entry_decomposition hM n s j
    push_cast at h
    rw [← h]
    field_simp
  rw [complex_exponential_phase, hq, root_of_unity_gaussian_theta_transformations, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma membership_gaussian_theta_transformations (hM : 0 < M) {m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ}
    (n : indexed_sigma_type m → Fin g → ℤ) : complex_exponential_phase n ∈ cyclotomic_subfield M := by
  rw [as_power_formula hM]
  exact Subfield.zpow_mem (cyclotomic_subfield M)
    (Subfield.subset_closure (Set.mem_singleton (root_of_unity_gaussian_theta_transformations M 1))) _

private lemma is_symm_gaussian_theta_transformations {m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ}
    (n : indexed_sigma_type m → Fin g → ℤ) : (outer_product_matrix_gaussian_theta_transformations n).IsSymm := by
  ext j k
  simp [outer_product_matrix_gaussian_theta_transformations, Matrix.sum_apply, mul_comm]

private lemma scaled_entry_denominator_one (hM : 0 < M)
    {m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ} (n : indexed_sigma_type m → Fin g → ℤ)
    (j k : Fin g) : (((M ^ 2 : ℕ) : ℚ) * outer_product_matrix_gaussian_theta_transformations n j k).den = 1 := by
  have h : ((M ^ 2 : ℕ) : ℚ) * outer_product_matrix_gaussian_theta_transformations n j k =
      ((∑ s, ((M : ℤ) * n s j + (((sigma_fst_extract s).1 j : ℕ) : ℤ)) *
        ((M : ℤ) * n s k + (((sigma_fst_extract s).1 k : ℕ) : ℤ)) : ℤ) : ℚ) := by
    simp only [outer_product_matrix_gaussian_theta_transformations, Matrix.sum_apply, Matrix.of_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have hj := scaled_entry_decomposition hM n s j
    have hk := scaled_entry_decomposition hM n s k
    push_cast at hj hk
    rw [← hj, ← hk]
    ring
  rw [h]
  exact Rat.den_intCast _

private lemma denominator_of_scaled_rational_is_one (hM : 0 < M)
    {m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ} (n : indexed_sigma_type m → Fin g → ℤ)
    (j : Fin g) : (((M ^ 2 : ℕ) : ℚ) * right_component_sum_gaussian_theta_transformations n j).den = 1 := by
  have h : ((M ^ 2 : ℕ) : ℚ) * right_component_sum_gaussian_theta_transformations n j =
      ((∑ s : indexed_sigma_type m, if s.1.isRight then
        (M : ℤ) * ((M : ℤ) * n s j + (((sigma_fst_extract s).1 j : ℕ) : ℤ)) else 0 : ℤ) : ℚ) := by
    simp only [right_component_sum_gaussian_theta_transformations, Finset.sum_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have hj := scaled_entry_decomposition hM n s j
    push_cast at hj
    split_ifs
    · rw [← hj]
      ring
    · simp
  rw [h]
  exact Rat.den_intCast _

theorem main_result_gaussian_theta_transformations_2 : denominator_bound_property_gaussian_theta_transformations g M := by
  intro hfin hM m A v
  have hsub : Set.Finite
      {n : indexed_sigma_type m → Fin g → ℤ | outer_product_matrix_gaussian_theta_transformations n = A ∧ right_component_sum_gaussian_theta_transformations n = v} :=
    (hfin hM m A).subset fun n hn => hn.1
  have : Finite {n : indexed_sigma_type m → Fin g → ℤ //
      outer_product_matrix_gaussian_theta_transformations n = A ∧ right_component_sum_gaussian_theta_transformations n = v} := hsub.to_subtype
  let _ := Fintype.ofFinite {n : indexed_sigma_type m → Fin g → ℤ //
      outer_product_matrix_gaussian_theta_transformations n = A ∧ right_component_sum_gaussian_theta_transformations n = v}
  refine ⟨?_, fun kernel_nonzero => ?_⟩
  · rw [theta_series_at_point, tsum_fintype]
    exact Subfield.sum_mem _ fun n _ => membership_gaussian_theta_transformations hM n.1
  · obtain ⟨n, hA, boolean_component_weight⟩ : ∃ n : indexed_sigma_type m → Fin g → ℤ,
        outer_product_matrix_gaussian_theta_transformations n = A ∧ right_component_sum_gaussian_theta_transformations n = v := by
      by_contra h
      apply kernel_nonzero
      have : IsEmpty {n : indexed_sigma_type m → Fin g → ℤ //
          outer_product_matrix_gaussian_theta_transformations n = A ∧ right_component_sum_gaussian_theta_transformations n = v} := ⟨fun n => h ⟨n.1, n.2⟩⟩
      rw [theta_series_at_point, tsum_empty]
    subst hA boolean_component_weight
    exact ⟨is_symm_gaussian_theta_transformations n, scaled_entry_denominator_one hM n,
      denominator_of_scaled_rational_is_one hM n⟩

end bounded_height_framework.gaussian_theta_transformations
