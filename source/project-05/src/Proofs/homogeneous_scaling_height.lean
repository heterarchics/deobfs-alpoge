import Proofs.nondegenerate_form_lift

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open MvPolynomial

variable {F : Type} [Field F] {δ : ℕ}

private theorem eval_homogeneous_smul_matrix_quadratic_forms {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ)
    (a : F) (x : Fin 2 → F) : eval (a • x) p = a ^ δ * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i ∈ d.support, d i = δ := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem homogeneous_form_data.lift_smul_form_lift_and_degenerate_orbits (f : homogeneous_form_data F δ) (a : F) (x : Fin 2 → F) :
    f.lift (a • x) = a ^ δ • f.lift x := by
  funext e
  simp only [homogeneous_form_data.lift, Pi.smul_apply, smul_eq_mul]
  exact eval_homogeneous_smul_matrix_quadratic_forms (f.homogeneous e) a x

private theorem homogeneous_form_data.iterate_lift_smul (f : homogeneous_form_data F δ) (a : F) (x : Fin 2 → F) (n : ℕ) :
    f.lift^[n] (a • x) = a ^ (δ ^ n) • f.lift^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, f.lift_smul_form_lift_and_degenerate_orbits, ← pow_mul, pow_succ]

private theorem smul_mul_height_conjectures_and_cross_ratio (b c : F) (u v : Fin 2 → F) :
    differential_resultant_numerator (b • u) (c • v) = b * c * differential_resultant_numerator u v := by
  simp only [differential_resultant_numerator, Pi.smul_apply, smul_eq_mul]
  ring

theorem nondegenerate_scalar_invariance_holds : nondegenerate_scalar_invariance := by
  intro F _ δ f a x ha
  have key : ∀ i j : ℕ, differential_resultant_numerator (f.lift^[i] (a • x)) (f.lift^[j] (a • x)) = 0 ↔
      differential_resultant_numerator (f.lift^[i] x) (f.lift^[j] x) = 0 := by
    intro i j
    rw [f.iterate_lift_smul, f.iterate_lift_smul, smul_mul_height_conjectures_and_cross_ratio]
    simp [ha]
  simp only [homogeneous_form_data.has_degenerate_orbit, key, smul_ne_zero_iff_right ha]
end bounded_height_framework.height_conjectures_and_cross_ratio
