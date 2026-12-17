module
public import Proofs.bounded_function_product
public import Proofs.qexp_subgroup_closure

@[expose] public section
namespace valuation_height_bounds_3

open UpperHalfPlane

variable {σ : Type*} {N : ℕ} {S : Subring ℂ} {I : AddSubgroup ℂ} {P Q : ℍ → MvPolynomial σ ℂ}

private theorem constant_one_has_integral_growth :
    all_coeffs_qexp_in_subgroup (σ := σ) N S.toAddSubgroup fun _ => 1 := by
  simpa using constant_polynomial_preserves_qexp_subgroup (σ := σ) (growth_with_coefficients_in_subgroup.const (N := N) (I := S.toAddSubgroup) S.one_mem)

theorem all_coeffs_qexp_in_subgroup.mul (hN : 0 < N) (hI : ∀ x ∈ S, ∀ y ∈ I, x * y ∈ I)
    (hP : all_coeffs_qexp_in_subgroup N S.toAddSubgroup P) (hQ : all_coeffs_qexp_in_subgroup N I Q) :
    all_coeffs_qexp_in_subgroup N I fun τ => P τ * Q τ := by
  classical
  intro m
  change growth_with_coefficients_in_subgroup N I fun τ => (P τ * Q τ).coeff m
  simp only [MvPolynomial.coeff_mul]
  exact growth_with_coefficients_in_subgroup.eval_finset_sum_valuation_height_bounds_5 _ fun x _ =>
    growth_with_coefficients_in_subgroup.mul hN (fun a ha b hb => hI a ha b hb) (hP x.1) (hQ x.2)

theorem all_coeffs_qexp_in_subgroup.mul' (hN : 0 < N) (hI : ∀ x ∈ S, ∀ y ∈ I, x * y ∈ I)
    (hP : all_coeffs_qexp_in_subgroup N I P) (hQ : all_coeffs_qexp_in_subgroup N S.toAddSubgroup Q) :
    all_coeffs_qexp_in_subgroup N I fun τ => P τ * Q τ := by
  rw [show (fun τ => P τ * Q τ) = fun τ => Q τ * P τ from funext fun τ => mul_comm _ _]
  exact hQ.mul hN hI hP


theorem all_coeffs_qexp_in_subgroup.pow (hN : 0 < N) (hP : all_coeffs_qexp_in_subgroup N S.toAddSubgroup P) (n : ℕ) :
    all_coeffs_qexp_in_subgroup N S.toAddSubgroup fun τ => P τ ^ n := by
  induction n with
  | zero => simpa using constant_one_has_integral_growth (σ := σ) (N := N) (S := S)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hN (fun a ha b hb => S.mul_mem ha hb) hP

theorem all_coeffs_qexp_in_subgroup.eval₂ (hN : 0 < N) {ι : Type*} (Φ : MvPolynomial ι ℤ)
    {h : ι → ℍ → MvPolynomial σ ℂ} (hh : ∀ i, all_coeffs_qexp_in_subgroup N S.toAddSubgroup (h i)) :
    all_coeffs_qexp_in_subgroup N S.toAddSubgroup fun τ =>
      MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial σ ℂ)) (fun i => h i τ) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a =>
    have key : (fun τ => MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial σ ℂ)) (fun i => h i τ)
        (MvPolynomial.C a)) = fun _ => MvPolynomial.C ((a : ℤ) : ℂ) :=
      funext fun _ => by rw [MvPolynomial.eval₂_C]; simp
    rw [key]
    exact constant_polynomial_preserves_qexp_subgroup (growth_with_coefficients_in_subgroup.const (intCast_mem S a))
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hp.mul hN (fun a ha b hb => S.mul_mem ha hb) (hh i)

end valuation_height_bounds_3
