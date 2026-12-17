import Proofs.height_bound_substitution

noncomputable section
namespace bounded_height_framework_2.height_bound_framework
open MvPolynomial NumberField IsDedekindDomain

namespace evaluation_height_invariance

theorem homogeneous_poly_scaling_homogeneous_scaling_valuation_equivalence {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (c x y : R) : eval_two_var_poly G (c * x) (c * y) = c ^ q * eval_two_var_poly G x y := by
  have existence_special_eigenvector : (![c * x, c * y] : Fin 2 → R) = fun i => c * ![x, y] i := by
    ext i; fin_cases i <;> rfl
  unfold eval_two_var_poly
  rw [existence_special_eigenvector, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i ∈ d.support, d i = q := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem valuation_inequality_equivalence_homogeneous_scaling_valuation_equivalence {F : Type} [Field F] [NumberField F] {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q) {a b a₁ μ : 𝓞 F} (hb : b ≠ 0) (hμ : μ ≠ 0) (h : a₁ * b = μ * a)
    (v : HeightOneSpectrum (𝓞 F)) :
    v.intValuation (eval_two_var_poly G a₁ μ) < max (v.intValuation a₁) (v.intValuation μ) ^ q ↔
      v.intValuation (eval_two_var_poly G a b) < max (v.intValuation a) (v.intValuation b) ^ q := by
  have complex_sign_to_zmod2 : b ^ q * eval_two_var_poly G a₁ μ = μ ^ q * eval_two_var_poly G a b := by
    rw [← homogeneous_poly_scaling_homogeneous_scaling_valuation_equivalence hG, ← homogeneous_poly_scaling_homogeneous_scaling_valuation_equivalence hG, mul_comm b a₁, h, mul_comm b μ]
  have e1 : v.intValuation b ^ q * v.intValuation (eval_two_var_poly G a₁ μ) =
      v.intValuation μ ^ q * v.intValuation (eval_two_var_poly G a b) := by
    simpa only [map_mul, map_pow] using congrArg v.intValuation complex_sign_to_zmod2
  have e2 : v.intValuation b * max (v.intValuation a₁) (v.intValuation μ) =
      v.intValuation μ * max (v.intValuation a) (v.intValuation b) := by
    rw [← max_mul_mul_left, ← max_mul_mul_left, ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm b a₁, h,
      mul_comm b μ]
  have pb : 0 < v.intValuation b ^ q := zero_lt_iff.mpr (pow_ne_zero _ (v.intValuation_ne_zero _ hb))
  have h_neg_vec_bound_4 : 0 < v.intValuation μ ^ q := zero_lt_iff.mpr (pow_ne_zero _ (v.intValuation_ne_zero _ hμ))
  rw [← mul_lt_mul_iff_right₀ pb, e1, ← mul_pow, e2, mul_pow, mul_lt_mul_iff_right₀ h_neg_vec_bound_4]

end evaluation_height_invariance

theorem main_lemma_assembly : evaluation_height_invariance := by
  intro F _ _ q G a b a₁ μ hG hb hμ h
  unfold height_sum_def
  congr 1
  refine finsum_congr fun v => ?_
  rw [propext (evaluation_height_invariance.valuation_inequality_equivalence_homogeneous_scaling_valuation_equivalence hG hb hμ h v)]

end bounded_height_framework_2.height_bound_framework
