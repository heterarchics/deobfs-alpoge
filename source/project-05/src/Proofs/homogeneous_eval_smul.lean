module
public import Proofs.nondegenerate_form_lift

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open MvPolynomial

private theorem eval_homogeneous_smul_matrix_quadratic_forms {σ F : Type} [Field F] {n : ℕ} {p : MvPolynomial σ F}
    (hp : p.IsHomogeneous n) (a : F) (x : σ → F) : eval (a • x) p = a ^ n * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hd]
  ring

theorem lift_homogeneous_result : lift_homogeneous := by
  intro F _ δ f a x
  funext e
  simp only [homogeneous_form_data.lift, Pi.smul_apply, smul_eq_mul]
  exact eval_homogeneous_smul_matrix_quadratic_forms (f.homogeneous e) a x

end bounded_height_framework.height_conjectures_and_cross_ratio
