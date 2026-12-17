module
public import Proofs.generic_smoothness_properties

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

private def affine_substitution_polynomial {d : ℕ} (D : MvPolynomial (Fin d) ℂ) (x v : Fin d → ℂ) :
    Polynomial ℂ :=
  aeval (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) D

private theorem affine_substitution_eval_eq {d : ℕ} (D : MvPolynomial (Fin d) ℂ) (x v : Fin d → ℂ)
    (z : ℂ) : (affine_substitution_polynomial D x v).eval z = eval (x + z • v) D := by
  unfold affine_substitution_polynomial
  induction D using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, aeval_X, map_mul, eval_X]
    congr 1
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem nonvanishing_locus_joined {d : ℕ} (D : MvPolynomial (Fin d) ℂ) {x y : Fin d → ℂ}
    (hx : eval x D ≠ 0) (hy : eval y D ≠ 0) :
    JoinedIn {s : Fin d → ℂ | eval s D ≠ 0} x y := by
  have hp : affine_substitution_polynomial D x (y - x) ≠ 0 := by
    intro h
    apply hx
    have := affine_substitution_eval_eq D x (y - x) 0
    rw [h] at this
    simpa using this.symm
  have h_factorization_13 : {z : ℂ | (affine_substitution_polynomial D x (y - x)).IsRoot z}.Countable :=
    (Polynomial.finite_setOfPred_isRoot hp).countable
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hconn := h_factorization_13.isPathConnected_compl_of_one_lt_rank hrank
  have h0 : (0 : ℂ) ∈ {z : ℂ | (affine_substitution_polynomial D x (y - x)).IsRoot z}ᶜ := by
    simp [Polynomial.IsRoot, affine_substitution_eval_eq, hx]
  have h1 : (1 : ℂ) ∈ {z : ℂ | (affine_substitution_polynomial D x (y - x)).IsRoot z}ᶜ := by
    simp [Polynomial.IsRoot, affine_substitution_eval_eq, hy]
  have hj := (hconn.joinedIn 0 h0 1 h1).map
    (f := fun z : ℂ => x + z • (y - x)) (by fun_prop)
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hj
  refine hj.mono ?_
  rintro _ ⟨z, hz, rfl⟩
  simpa [Polynomial.IsRoot, affine_substitution_eval_eq] using hz

public theorem nonvanishing_locus_connected_gaussian_theta_transformations_3 : nonvanishing_locus_connected_gaussian_theta_transformations_2 := by
  intro d D hD
  have kernel_nonzero : {s : Fin d → ℂ | eval s D ≠ 0}.Nonempty := by
    by_contra h
    apply hD
    apply MvPolynomial.funext
    intro s
    by_contra hs
    exact h ⟨s, by simpa using hs⟩
  refine (isPathConnected_iff.2 ⟨kernel_nonzero, fun x hx y hy => ?_⟩).isConnected
  exact nonvanishing_locus_joined D hx hy

end bounded_height_framework_2.gaussian_theta_transformations
