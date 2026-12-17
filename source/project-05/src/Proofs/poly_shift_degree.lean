module
public import Proofs.resultant_separability

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

namespace comp_add_const_degree

theorem natDegree_comp_add_const (f : ℤ[X]) (s : ℤ) : (f.comp (X + C s)).natDegree = f.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

theorem comp_add_const_ne_zero {f : ℤ[X]} (hf : f ≠ 0) (s : ℤ) : f.comp (X + C s) ≠ 0 := by
  intro h
  have hl := leadingCoeff_comp (p := f) (q := X + C s) (by rw [natDegree_X_add_C]; exact one_ne_zero)
  rw [h, leadingCoeff_zero, leadingCoeff_X_add_C, one_pow, mul_one] at hl
  exact hf (leadingCoeff_eq_zero.mp hl.symm)

end comp_add_const_degree

open comp_add_const_degree in
theorem shift_invariance_bundle : comp_add_const_degree := by
  intro f S
  unfold prod_nu_pow
  by_cases hf : f = 0
  · subst hf
    simp only [zero_comp, Finset.prod_const, natDegree_zero, mul_zero]
    exact Nat.le_zero.mp ((natDegree_pow_le).trans (by simp))
  · rw [natDegree_prod _ _ (fun s _ => comp_add_const_ne_zero hf s)]
    simp only [natDegree_comp_add_const, Finset.sum_const, smul_eq_mul]

end bounded_height_framework.squarefree_value_density_3
