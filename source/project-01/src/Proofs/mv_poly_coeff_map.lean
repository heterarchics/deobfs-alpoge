module
public import Proofs.frobenius_det_vanishing

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting

open MvPolynomial

private noncomputable def map_coeff_linear_descent_data_frobenius_lifting {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) : MvPolynomial σ k :=
  ∑ m ∈ R.support, monomial m (f (R.coeff m))

private lemma map_coeff_linear_coeff {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) (m : σ →₀ ℕ) :
    (map_coeff_linear_descent_data_frobenius_lifting f R).coeff m = f (R.coeff m) := by
  classical
  rw [map_coeff_linear_descent_data_frobenius_lifting, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, map_zero]

private lemma map_coeff_linear_eval {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) (t : σ → k) :
    eval t (map_coeff_linear_descent_data_frobenius_lifting f R) = f (eval (fun i => algebraMap k G (t i)) R) := by
  rw [map_coeff_linear_descent_data_frobenius_lifting, map_sum, eval_eq, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [eval_monomial, Finsupp.prod, ← map_pow, ← map_prod, ← Algebra.commutes,
    ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem mv_poly_eval_injective_holds : mv_poly_eval_injective := by
  intro k G σ _ _ _ _ P Q h
  rw [← sub_eq_zero]
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  refine (Module.forall_dual_apply_eq_zero_iff k _).mp fun f => ?_
  have hf : map_coeff_linear_descent_data_frobenius_lifting f (P - Q) = 0 := MvPolynomial.funext fun t => by
    rw [map_coeff_linear_eval, map_sub, h t, sub_self, map_zero, map_zero]
  simpa [map_coeff_linear_coeff] using congrArg (fun R => R.coeff m) hf

end bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting
