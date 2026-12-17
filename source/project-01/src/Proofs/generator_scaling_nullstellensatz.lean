module

public import Proofs.invariant_conjecture_locus
public import Proofs.gaussian_theta_nullstellensatz

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {ι : Type} {d : ℕ}

private lemma aeval_coord_eval_commute (𝒢 : coordinate_change_data ι d) (x : ι → ℂ) (R : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.coord_change_map x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp, coordinate_change_data.coord_change_map]

private lemma eval_eval2_composition_gaussian_theta_transformations_3 (𝒢 : coordinate_change_data ι d) (x : ι → ℂ) (q : MvPolynomial ι ℂ)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (E.eval₂ (aeval 𝒢.coord).toRingHom q) = eval_poly_at_point_gaussian_theta_transformations E (𝒢.coord_change_map x) (eval x q) := by
  rw [eval_poly_at_point_gaussian_theta_transformations, Polynomial.eval_map, Polynomial.hom_eval₂,
    show (eval x).comp (aeval 𝒢.coord).toRingHom = eval (𝒢.coord_change_map x) from
      RingHom.ext fun R => aeval_coord_eval_commute 𝒢 x R]

private lemma prime_ideal_nullstellensatz_gaussian_theta_transformations_2 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (q : MvPolynomial ι ℂ) (hq : ∀ x ∈ zeroLocus ℂ P, eval x q = 0) :
    q ∈ P := by
  have : q ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    simpa [MvPolynomial.coe_aeval_eq_eval] using hq x hx
  rwa [vanishingIdeal_zeroLocus_eq_radical, hP.radical] at this

private lemma integral_dependence_into_prime_ideal [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (𝒢 : coordinate_change_data ι d)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, eval_poly_at_point_gaussian_theta_transformations E (𝒢.coord_change_map x) (x i) = 0) (B : MvPolynomial ι ℂ) :
    ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      E.eval₂ (aeval 𝒢.coord).toRingHom B ∈ P := by
  set φ : MvPolynomial (Fin d) ℂ →+* MvPolynomial ι ℂ := (aeval 𝒢.coord).toRingHom
  let _ : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    ((Ideal.Quotient.mk P).comp φ).toAlgebra
  have main_conjunction_third_group_holds : ∀ (p : Polynomial (MvPolynomial (Fin d) ℂ)) (q : MvPolynomial ι ℂ),
      Polynomial.aeval (Ideal.Quotient.mk P q) p = Ideal.Quotient.mk P (p.eval₂ φ q) := by
    intro p q
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  have hX : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P (X i)) := by
    intro i
    obtain ⟨E, he_exists, hE⟩ := hint i
    refine ⟨E, he_exists, ?_⟩
    rw [← Polynomial.aeval_def, main_conjunction_third_group_holds, Ideal.Quotient.eq_zero_iff_mem]
    refine prime_ideal_nullstellensatz_gaussian_theta_transformations_2 hP _ fun x hx => ?_
    rw [eval_eval2_composition_gaussian_theta_transformations_3, eval_X]
    exact hE x hx
  have hB : IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P B) := by
    induction B using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk P (C a) =
          algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) := by
        simp [RingHom.algebraMap_toAlgebra, φ]
      rw [this]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      exact hp.mul (hX i)
  obtain ⟨E, he_exists, hE⟩ := hB
  refine ⟨E, he_exists, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← main_conjunction_third_group_holds, Polynomial.aeval_def]
  exact hE

private lemma nonvanishing_witness_outside_ideal [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (𝒢 : coordinate_change_data ι d)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, eval_poly_at_point_gaussian_theta_transformations E (𝒢.coord_change_map x) (x i) = 0)
    {B : MvPolynomial ι ℂ} (hB : B ∉ P) :
    ∃ c : MvPolynomial (Fin d) ℂ, c ≠ 0 ∧
      ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map x) c ≠ 0 → eval x B ≠ 0 := by
  obtain ⟨E, he_exists, hE⟩ := integral_dependence_into_prime_ideal hP 𝒢 hint B
  obtain ⟨q, q_exists, hq⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd E he_exists.ne_zero 0
  rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hq
  rw [map_zero, sub_zero] at q_exists
  have neg_j_tau_product : q.eval₂ (aeval 𝒢.coord).toRingHom B ∈ P := by
    rw [q_exists, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at hE
    exact (hP.mem_or_mem hE).resolve_left fun h => hB (hP.mem_of_pow_mem _ h)
  refine ⟨q.coeff 0, hq, fun x hx hc h0 => hc ?_⟩
  have h : eval x (q.eval₂ (aeval 𝒢.coord).toRingHom B) = 0 := by
    simpa [MvPolynomial.coe_aeval_eq_eval] using hx _ neg_j_tau_product
  rw [eval_eval2_composition_gaussian_theta_transformations_3, h0, eval_poly_at_point_gaussian_theta_transformations,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
  exact h

private def coordinate_change_data.scale_generator_by_polynomial (𝒢 : coordinate_change_data ι d) (c : MvPolynomial (Fin d) ℂ) :
    coordinate_change_data ι d :=
  { 𝒢 with field_sum_sq_bound := 𝒢.field_sum_sq_bound * c, index_zero_index_type_constructors_3 := fun i => Polynomial.C c * 𝒢.index_zero_index_type_constructors_3 i }

private lemma scaled_denominator_nonvanishing (𝒢 : coordinate_change_data ι d) (c : MvPolynomial (Fin d) ℂ)
    (s : Fin d → ℂ) (hs : eval s (𝒢.scale_generator_by_polynomial c).field_sum_sq_bound ≠ 0) :
    eval s 𝒢.field_sum_sq_bound ≠ 0 ∧ eval s c ≠ 0 := by
  change eval s (𝒢.field_sum_sq_bound * c) ≠ 0 at hs
  rw [map_mul] at hs
  exact mul_ne_zero_iff.mp hs

private lemma scaling_preserves_relation_gaussian_theta_transformations {P : Ideal (MvPolynomial ι ℂ)} {h : MvPolynomial ι ℂ}
    (𝒢 : coordinate_change_data ι d) (hG : 𝒢.good_frame_structure_algebraic_number_theory_minkowski P h) {c : MvPolynomial (Fin d) ℂ}
    (hc : c ≠ 0) : (𝒢.scale_generator_by_polynomial c).good_frame_structure_algebraic_number_theory_minkowski P h := by
  obtain ⟨hm, hirr, hD, hind, hint, hF, hnum, last_component_3, hsep⟩ := hG
  refine ⟨hm, hirr, mul_ne_zero hD hc, hind, hint, hF, fun x hx hx0 => ?_,
    fun s y hs hy => last_component_3 s y (scaled_denominator_nonvanishing 𝒢 c s hs).1 hy,
    fun s hs => hsep s (scaled_denominator_nonvanishing 𝒢 c s hs).1⟩
  obtain ⟨hhx, scaled_denominator_result⟩ := hnum x hx (scaled_denominator_nonvanishing 𝒢 c _ hx0).1
  refine ⟨hhx, fun i => ?_⟩
  change eval (𝒢.coord_change_map x) (𝒢.field_sum_sq_bound * c) * x i =
    eval_poly_at_point_gaussian_theta_transformations (Polynomial.C c * 𝒢.index_zero_index_type_constructors_3 i) (𝒢.coord_change_map x) (eval x 𝒢.sep)
  rw [map_mul, eval_poly_at_point_gaussian_theta_transformations, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C,
    Polynomial.eval_C, ← eval_poly_at_point_gaussian_theta_transformations, ← scaled_denominator_result i]
  ring

public theorem main_theorem_gaussian_theta_transformations_9 : locus_density_conjecture := by
  intro ι _ P h d 𝒢 B hP hG hB
  obtain ⟨c, hc, h_nonvanishing_6⟩ := nonvanishing_witness_outside_ideal hP 𝒢 hG.2.2.2.2.1 hB
  refine (zero_locus_density_property_instance ι P h d (𝒢.scale_generator_by_polynomial c) hP
    (scaling_preserves_relation_gaussian_theta_transformations 𝒢 hG hc)).trans (closure_mono ?_)
  rintro x ⟨hx, hx0⟩
  obtain ⟨hD, hcx⟩ := scaled_denominator_nonvanishing 𝒢 c _ hx0
  exact ⟨hx, hD, h_nonvanishing_6 x hx hcx⟩

end bounded_height_framework_2.gaussian_theta_transformations
