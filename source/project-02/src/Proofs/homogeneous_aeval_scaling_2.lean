import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace aeval_homogeneous_scaling_2

theorem aeval_homogeneous_scaling {L : Type} [Field L] {ι : Type} [Fintype ι] (G : MvPolynomial ι L) (e : ℕ)
    (hG : G.IsHomogeneous e) (c : L) (y : ι → L) :
    MvPolynomial.aeval (c • y) G = c ^ e * MvPolynomial.aeval y G := by
  change MvPolynomial.eval (c • y) G = c ^ e * MvPolynomial.eval y G
  simp only [MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hG (MvPolynomial.mem_support_iff.mp hd)
  have total_coeff_degree : ∑ i, d i = e := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

end aeval_homogeneous_scaling_2

theorem aeval_homogeneous_scaling_2 : scale_params := by
  intro L K _ _ _ X y c hc
  refine ⟨fun ⟨hy, h⟩ => ⟨smul_ne_zero hc hy, fun G e hG hX => ?_⟩,
    fun r v ⟨G, H, e, hG, hH, h_elimination_bound, hr, frame_derivative_formula⟩ => ?_⟩
  · rw [aeval_homogeneous_scaling_2.aeval_homogeneous_scaling G e hG, h G e hG hX, mul_zero]
  · refine ⟨G, H, e, hG, hH, ?_, hr, ?_⟩
    · rw [aeval_homogeneous_scaling_2.aeval_homogeneous_scaling H e hH]
      exact mul_ne_zero (pow_ne_zero _ hc) h_elimination_bound
    · rw [aeval_homogeneous_scaling_2.aeval_homogeneous_scaling G e hG, aeval_homogeneous_scaling_2.aeval_homogeneous_scaling H e hH, frame_derivative_formula,
        mul_div_mul_left _ _ (pow_ne_zero _ hc)]

end bounded_height_framework.schanuel_main
