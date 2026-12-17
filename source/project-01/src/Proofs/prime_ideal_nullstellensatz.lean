module
public import Proofs.generic_injectivity_locus

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {ι : Type} {d : ℕ}

private lemma eval_aeval_coord_commute_gaussian_theta_transformations_3 (𝒢 : coordinate_change_data ι d) (x : ι → ℂ) (R : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.coord_change_map x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp, coordinate_change_data.coord_change_map]

private lemma eval_composition_with_polynomial (𝒢 : coordinate_change_data ι d) (x : ι → ℂ) (q : MvPolynomial ι ℂ)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (E.eval₂ (aeval 𝒢.coord).toRingHom q) = eval_poly_at_point_gaussian_theta_transformations E (𝒢.coord_change_map x) (eval x q) := by
  rw [eval_poly_at_point_gaussian_theta_transformations, Polynomial.eval_map, Polynomial.hom_eval₂,
    show (eval x).comp (aeval 𝒢.coord).toRingHom = eval (𝒢.coord_change_map x) from
      RingHom.ext fun R => eval_aeval_coord_commute_gaussian_theta_transformations_3 𝒢 x R]

private lemma eval_vanishes_on_ideal_gaussian_theta_transformations {P : Ideal (MvPolynomial ι ℂ)} {x : ι → ℂ}
    (hx : x ∈ zeroLocus ℂ P) {p : MvPolynomial ι ℂ} (hp : p ∈ P) : eval x p = 0 := by
  simpa [MvPolynomial.coe_aeval_eq_eval] using hx p hp

private lemma prime_ideal_nullstellensatz_gaussian_theta_transformations_3 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)} (hP : P.IsPrime)
    (q : MvPolynomial ι ℂ) (hq : ∀ x ∈ zeroLocus ℂ P, eval x q = 0) : q ∈ P := by
  have : q ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    simpa [MvPolynomial.coe_aeval_eq_eval] using hq x hx
  rwa [vanishingIdeal_zeroLocus_eq_radical, hP.radical] at this

private lemma prime_ideal_integral_dependence [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)} (hP : P.IsPrime)
    (𝒢 : coordinate_change_data ι d)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, eval_poly_at_point_gaussian_theta_transformations E (𝒢.coord_change_map x) (x i) = 0)
    (q : MvPolynomial ι ℂ) :
    letI : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
      ((Ideal.Quotient.mk P).comp (aeval 𝒢.coord).toRingHom).toAlgebra
    IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q) := by
  let : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    ((Ideal.Quotient.mk P).comp (aeval 𝒢.coord).toRingHom).toAlgebra
  have hX : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P (X i)) := by
    intro i
    obtain ⟨E, hE, h_poly_comb_prop⟩ := hint i
    refine ⟨E, hE, ?_⟩
    have hmem : E.eval₂ (aeval 𝒢.coord).toRingHom (X i) ∈ P :=
      prime_ideal_nullstellensatz_gaussian_theta_transformations_3 hP _ fun x hx => by rw [eval_composition_with_polynomial, eval_X]; exact h_poly_comb_prop x hx
    have h1 := (Ideal.Quotient.eq_zero_iff_mem).2 hmem
    rw [Polynomial.hom_eval₂] at h1
    exact h1
  induction q using MvPolynomial.induction_on with
  | C c =>
    have : Ideal.Quotient.mk P (C c) =
        algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C c) := by
      simp [RingHom.algebraMap_toAlgebra]
    rw [this]
    exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul]; exact hp.mul (hX i)

public theorem prime_ideal_transfer_unconditional : prime_ideal_transfer_gaussian_theta_transformations := by
  intro ι _ P h d 𝒢 hP hpres g hg
  have := hP
  let : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    ((Ideal.Quotient.mk P).comp (aeval 𝒢.coord).toRingHom).toAlgebra
  obtain ⟨Q, h_witness_exists_2, hQ⟩ := prime_ideal_integral_dependence hP 𝒢 hpres.2.2.2.2.1 g
  have hg' : Ideal.Quotient.mk P g ≠ 0 := fun h0 => hg (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  obtain ⟨q, hQq, product_rule_arg⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q h_witness_exists_2.ne_zero 0
  have zero_character_bounded_denominator : q.coeff 0 ≠ 0 := by
    intro h0
    apply product_rule_arg
    simpa [Polynomial.X_dvd_iff] using h0
  have denominator_exists : q.eval₂ ((Ideal.Quotient.mk P).comp (aeval 𝒢.coord).toRingHom)
      (Ideal.Quotient.mk P g) = 0 := by
    have h2 : Q.eval₂ ((Ideal.Quotient.mk P).comp (aeval 𝒢.coord).toRingHom)
        (Ideal.Quotient.mk P g) = 0 := hQ
    rw [hQq, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_C, map_zero, sub_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hg')
  rw [← Polynomial.hom_eval₂] at denominator_exists
  have hmem := Ideal.Quotient.eq_zero_iff_mem.1 denominator_exists
  refine ⟨q.coeff 0, zero_character_bounded_denominator, fun x hx hgx => ?_⟩
  have h3 := eval_vanishes_on_ideal_gaussian_theta_transformations hx hmem
  rw [Polynomial.hom_eval₂, hgx, Polynomial.eval₂_at_zero] at h3
  exact (eval_aeval_coord_commute_gaussian_theta_transformations_3 𝒢 x _).symm.trans h3

end bounded_height_framework_2.gaussian_theta_transformations
