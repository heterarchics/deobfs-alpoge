module
public import Proofs.diophantine_bound_params

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2

theorem nonzero_poly_lower_bound {F : MvPolynomial (Fin 2) ℤ} (hF : F ≠ 0) : 1 ≤ continuity_law_structure F := by
  obtain ⟨m, hm⟩ : F.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hF (MvPolynomial.support_eq_empty.mp h)
  have hc : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hc
  unfold continuity_law_structure
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

end bounded_height_framework.diophantine_approximation_bounds_2
