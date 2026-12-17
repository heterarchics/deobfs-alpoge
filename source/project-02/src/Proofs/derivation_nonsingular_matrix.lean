module
public import Proofs.derivation_kernel_field
public import Proofs.linear_indep_submatrix

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.resultant_valuation_derivations
open diophantine_approximation_height_bounds

private theorem derivation_sum_linearity {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (d : ι → Derivation ℚ K K) (y : K) : (∑ a ∈ s, c a • d a) y = ∑ a ∈ s, c a * d a y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih,
      smul_eq_mul]

theorem pair_matrix_nonsingular_det (P : Pair) (b : Fin (P.M + 1)) :
    ∃ σ : Fin P.n → Fin (P.M + 1), (Matrix.of fun i j => P.shift_deriv j (P.x (σ i) / P.x b)).det ≠ 0 := by
  refine linear_independence_implies_nonsingular_submatrix_resultant_valuation_derivations (fun l j => P.shift_deriv j (P.x l / P.x b)) fun c hc => ?_
  have hE : ∑ j, c j • P.shift_deriv j = 0 := by
    refine derivation_vanishing_ratios_implies_zero P b _ fun l => ?_
    rw [derivation_sum_linearity (K := P.K)]
    simpa only [mul_comm (c _)] using hc l
  funext j
  exact Fintype.linearIndependent_iff.mp P.shift_deriv.linearIndependent c hE j

end bounded_height_framework.height_bound_counting_lift.resultant_valuation_derivations
