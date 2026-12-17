module
public import Proofs.empty_module_21
public import Proofs.pderiv_degree_reduction
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.matrix_filtration_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace pderiv_bound_preservation

theorem pderiv_preserves_bound_pderiv_bound_preservation {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (l : List σ) :
    main_estimates_and_descent (2 ^ l.length * g) (l.foldr (fun i Q => pderiv i Q) P) := by
  induction l with
  | nil => simpa using hP
  | cons i l ih =>
    have h := polynomial_l1_norm_height.pderiv_height ih i
    rw [List.length_cons, pow_succ, mul_comm (2 ^ l.length) 2, mul_assoc]
    exact h

end pderiv_bound_preservation

open pderiv_bound_preservation in
theorem variable_elimination_step_holds : pderiv_bound_preservation := by
  intro g Z F _ _ _ _ U H z hH hE hX
  obtain ⟨P, hP0, hPb, hPz⟩ := hX
  have hinj : Function.Injective (map (algebraMap ℤ F) : MvPolynomial U ℤ → MvPolynomial U F) :=
    map_injective _ (algebraMap ℤ F).injective_int
  obtain ⟨l, j, hl, h_k_exists_2⟩ := bounded_height_framework.V.algebraic_independence_bounding.dual_extension_main_theorem.step_indicator_diff_orthogonal_pair_lattice_steps Z ℤ F U H z P hE
    (fun h0 => hP0 (hinj (by rw [h0, map_zero]))) hPz
  have hg : g ≤ 2 ^ g * g := Nat.le_mul_of_pos_left g (Nat.two_pow_pos g)
  refine ⟨j, j.2, _, fun i => ?_, h_k_exists_2⟩
  by_cases hi : i = j
  · subst hi
    rw [Function.update_self]
    refine polynomial_l1_norm_height.rename_preserves_bound_admissible_structure_main_existence (polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding ?_ (pderiv_preserves_bound_pderiv_bound_preservation hPb l)) _
    exact Nat.mul_le_mul_right g (Nat.pow_le_pow_right two_pos (hl.trans hPb.1))
  · rw [Function.update_of_ne hi]
    exact polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding hg (hH i)

end valuation_height_bounds_3.matrix_filtration_data
