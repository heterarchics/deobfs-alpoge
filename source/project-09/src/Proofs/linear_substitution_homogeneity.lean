module
public import Proofs.homogeneous_ideal_membership_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.multivariate_ideal_membership

open MvPolynomial

namespace matrix_aeval_properties

variable {K : Type} [Field K] {n : ℕ}

theorem linear_substitution_on_variables (A B : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    matrix_aeval_hom_multivariate_ideal_membership B (∑ j, C (A i j) * X j) = ∑ k, C ((A * B) i k) * X k := by
  simp only [matrix_aeval_hom_multivariate_ideal_membership, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul, map_sum, mul_assoc]
  exact Finset.sum_comm

theorem linear_substitution_composition (A B : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K) :
    matrix_aeval_hom_multivariate_ideal_membership B (matrix_aeval_hom_multivariate_ideal_membership A f) = matrix_aeval_hom_multivariate_ideal_membership (A * B) f := by
  change (matrix_aeval_hom_multivariate_ideal_membership B).comp (aeval fun i => ∑ j, C (A i j) * X j) f = _
  rw [comp_aeval]
  simp only [linear_substitution_on_variables]
  rfl

theorem linear_substitution_identity (f : MvPolynomial (Fin n) K) : matrix_aeval_hom_multivariate_ideal_membership 1 f = f := by
  have h : (fun i : Fin n => ∑ j, C ((1 : Matrix (Fin n) (Fin n) K) i j) * X j) = X := by
    funext i
    simp [Matrix.one_apply, apply_ite C, ite_mul]
  change aeval _ f = f
  rw [h, aeval_X_left_apply]

theorem linear_substitution_preserves_homogeneity_linear_substitution_properties (A : Matrix (Fin n) (Fin n) K) {f : MvPolynomial (Fin n) K} {m : ℕ}
    (hf : f.IsHomogeneous m) : (matrix_aeval_hom_multivariate_ideal_membership A f).IsHomogeneous m := by
  have h := hf.aeval (fun i => ∑ j, C (A i j) * X j)
    (fun i => IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _)
  rwa [one_mul] at h

theorem aeval_linear_substitution_linear_substitution_properties (A : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K) (L : Type) [Field L]
    [Algebra K L] (t : Fin n → L) :
    aeval t (matrix_aeval_hom_multivariate_ideal_membership A f) = aeval (fun i => ∑ j, algebraMap K L (A i j) * t j) f := by
  rw [matrix_aeval_hom_multivariate_ideal_membership, comp_aeval_apply]
  simp [map_sum, aeval_X]

theorem eval_single_coefficient_homogeneous {h : MvPolynomial (Fin n) K} {m : ℕ} (hh : h.IsHomogeneous m) (i : Fin n) :
    eval (Pi.single i 1) h = h.coeff (Finsupp.single i m) := by
  rw [eval_eq']
  have H_product_rule : ∀ d : Fin n →₀ ℕ, ∏ j, (Pi.single i (1 : K) : Fin n → K) j ^ d j =
      if ∀ j, j ≠ i → d j = 0 then 1 else 0 := by
    intro d
    split_ifs with hd
    · refine Finset.prod_eq_one fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp [hd j hj]
    · obtain ⟨j, hj⟩ := not_forall.mp hd
      obtain ⟨hj, hdj⟩ := Classical.not_imp.mp hj
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hdj])
  simp only [H_product_rule, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Finsupp.single i m)]
  · refine ite_eq_left_iff.mpr fun hn => absurd ?_ hn
    intro j hj
    simp [Ne.symm hj]
  · intro d hd kernel_nonzero
    refine ite_eq_right_iff.mpr fun cubic_diophantine_bound_for_helper_fn => (kernel_nonzero ?_).elim
    have hdi : d = Finsupp.single i (d i) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Ne.symm hj, cubic_diophantine_bound_for_helper_fn j hj]
    have total_coeff_degree := hh (mem_support_iff.mp hd)
    rw [hdi, Finsupp.weight_single] at total_coeff_degree
    simp only [smul_eq_mul, Pi.one_apply, mul_one] at total_coeff_degree
    rw [hdi, total_coeff_degree]
  · intro hm
    rw [notMem_support_iff.mp hm, ite_self]

end matrix_aeval_properties

open matrix_aeval_properties in
theorem main_result_3 : matrix_aeval_properties := by
  intro K _ n A B f
  refine ⟨linear_substitution_composition A B f, linear_substitution_identity f, fun m hf => linear_substitution_preserves_homogeneity_linear_substitution_properties A hf,
    fun L _ _ t => aeval_linear_substitution_linear_substitution_properties A f L t, fun m h hf => ?_⟩
  have he := aeval_linear_substitution_linear_substitution_properties A f K (Pi.single ⟨0, h⟩ 1)
  rw [← eval_single_coefficient_homogeneous (linear_substitution_preserves_homogeneity_linear_substitution_properties A hf), ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  simpa [Pi.single_apply] using he

end bounded_height_framework.decomposition_data_divisor_weight_renamings.multivariate_ideal_membership
