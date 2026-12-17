module
public import Proofs.homogeneous_monomial_dependence
public import Proofs.injective_linear_map_family

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial Cardinal

variable {ι : Type} {P : Ideal (MvPolynomial ι ℂ)} {d : ℕ}

private lemma eval_map_eval_commutes (E : Polynomial (MvPolynomial (Fin d) ℂ))
    (coord : Fin d → MvPolynomial ι ℂ) (i : ι) (x : ι → ℂ) :
    eval x ((E.map (eval₂Hom C coord)).eval (X i)) =
      eval_poly_at_point_gaussian_theta_transformations E (fun j => eval x (coord j)) (x i) := by
  have hcomp : (eval x).comp (eval₂Hom C coord) =
      eval (fun j => eval x (coord j)) := by
    ext <;> simp
  rw [eval_poly_at_point_gaussian_theta_transformations, Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, hcomp, eval_X]

private lemma eval_map_mem_prime_ideal [Fintype ι] (hP : P.IsPrime)
    (E : Polynomial (MvPolynomial (Fin d) ℂ))
    (coord : Fin d → MvPolynomial ι ℂ) (i : ι)
    (hE : ∀ x ∈ zeroLocus ℂ P, eval_poly_at_point_gaussian_theta_transformations E (fun j => eval x (coord j)) (x i) = 0) :
    (E.map (eval₂Hom C coord)).eval (X i) ∈ P := by
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P, mem_vanishingIdeal_iff]
  intro x hx
  change eval x _ = 0
  rw [eval_map_eval_commutes]
  exact hE x hx

private lemma aeval_quotient_mk_commutes (coord : Fin d → MvPolynomial ι ℂ)
    (R : MvPolynomial (Fin d) ℂ) :
    aeval (fun j => Ideal.Quotient.mk P (coord j)) R = Ideal.Quotient.mk P (aeval coord R) :=
  (DFunLike.congr_fun (comp_aeval coord (Ideal.Quotient.mkₐ ℂ P)) R).symm

private lemma adjoin_is_integral_mod_prime [Fintype ι] (hP : P.IsPrime)
    (coord : Fin d → MvPolynomial ι ℂ) (hint : coordinate_monomial_dependence P coord) :
    Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range fun j => Ideal.Quotient.mk P (coord j)))
      (MvPolynomial ι ℂ ⧸ P) := by
  set S := Algebra.adjoin ℂ (Set.range fun j => Ideal.Quotient.mk P (coord j))
  let φ : MvPolynomial (Fin d) ℂ →+* S := eval₂Hom (algebraMap ℂ S) fun j =>
    ⟨Ideal.Quotient.mk P (coord j), Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hφ : (algebraMap S (MvPolynomial ι ℂ ⧸ P)).comp φ =
      (Ideal.Quotient.mk P).comp (eval₂Hom C coord) := by
    ext
    · simp [φ]
      rfl
    · simp [φ]
  have hX : ∀ i, IsIntegral S (Ideal.Quotient.mk P (X i)) := by
    intro i
    obtain ⟨E, he_exists, hE⟩ := hint i
    refine ⟨E.map φ, he_exists.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ, ← Polynomial.hom_eval₂, ← Polynomial.eval_map,
      Ideal.Quotient.eq_zero_iff_mem]
    exact eval_map_mem_prime_ideal hP E coord i hE
  constructor
  intro a
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hc : Ideal.Quotient.mk P (C c) = algebraMap S _ (algebraMap ℂ S c) := by
      rw [← IsScalarTower.algebraMap_apply]; rfl
    rw [hc]
    exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul]; exact hp.mul (hX i)

private theorem nonvanishing_polynomial_evaluation_outside_prime : nonvanishing_polynomial_evaluation_gaussian_theta_transformations := by
  intro ι _ P h d 𝒢 coord hP h𝒢 hint R hR hmem
  have := hP
  have : FaithfulSMul ℂ (MvPolynomial ι ℂ ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).mpr (algebraMap ℂ _).injective
  have hind : AlgebraicIndependent ℂ fun j => Ideal.Quotient.mk P (𝒢.coord j) := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro R' hR'
    by_contra kernel_nonzero
    apply h𝒢.2.2.2.1 R' kernel_nonzero
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← aeval_quotient_mk_commutes]
    exact hR'
  have hle : #(Fin d) ≤ Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ P) := hind.cardinalMk_le_trdeg
  have := adjoin_is_integral_mod_prime hP coord hint
  have hbasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ
    (fun j => Ideal.Quotient.mk P (coord j)) hle
  have house_zero_eq_zero_house_function_and_theta_polynomials : aeval (fun j => Ideal.Quotient.mk P (coord j)) R = 0 :=
    (aeval_quotient_mk_commutes coord R).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  exact hR (hbasis.1 (house_zero_eq_zero_house_function_and_theta_polynomials.trans (map_zero _).symm))

public theorem generic_property_holds_almost_everywhere : generic_property_almost_everywhere := by
  intro ι _ P h d 𝒢 hP h𝒢
  filter_upwards [almost_everywhere_injective_main ι P h d 𝒢 hP h𝒢] with a ha
  have hint := injective_linear_implies_monomial_dependence ι P d a ha
  exact ⟨nonvanishing_polynomial_evaluation_outside_prime ι P h d 𝒢 (linear_form_from_coefficients a) hP h𝒢 hint, hint⟩

end bounded_height_framework_2.gaussian_theta_transformations
