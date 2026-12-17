import Proofs.diophantine_bound_defs

section

namespace multivariate_polynomial_homogeneous.homogenization_diophantine_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2

theorem full_reduction_construction_lower_bound {F : MvPolynomial (Fin 2) ℤ} (hF : F ≠ 0) : 1 ≤ poly_coefficient_norm F := by
  obtain ⟨m, hm⟩ : F.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hF (MvPolynomial.support_eq_empty.mp h)
  have hc : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hc
  unfold poly_coefficient_norm
  exact h1.trans
      (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

end multivariate_polynomial_homogeneous.homogenization_diophantine_bounds
