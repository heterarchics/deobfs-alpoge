module
public import Proofs.abelian_height_morphism

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain Module
open scoped ENNReal

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private def fiber_equiv_primes_over (w : HeightOneSpectrum (𝓞 K)) :
    {w' : HeightOneSpectrum (𝓞 L) // HeightOneSpectrum.under (𝓞 K) w' = w} ≃
      w.asIdeal.primesOver (𝓞 L) where
  toFun w' := ⟨w'.1.asIdeal, w'.1.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal w'.2).symm⟩⟩
  invFun Q := ⟨⟨Q.1, Q.2.1, Ideal.ne_bot_of_mem_primesOver w.ne_bot Q.2⟩,
    HeightOneSpectrum.ext Q.2.2.over.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (K) in
private def height_one_spectrum_log_sum_gaussian_theta_transformations (w' : HeightOneSpectrum (𝓞 L)) : ℕ :=
  w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K)

private lemma sum_ef_equals_degree_gaussian_theta_transformations (w : HeightOneSpectrum (𝓞 K))
    [Fintype {w' : HeightOneSpectrum (𝓞 L) // HeightOneSpectrum.under (𝓞 K) w' = w}] :
    ∑ w' : {w' : HeightOneSpectrum (𝓞 L) // HeightOneSpectrum.under (𝓞 K) w' = w},
      height_one_spectrum_log_sum_gaussian_theta_transformations K w'.1 = finrank K L := by
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
    ← Ideal.sum_ramification_inertia_eq_finrank w.asIdeal (𝓞 L)]
  exact Fintype.sum_equiv (fiber_equiv_primes_over w) _ _ (fun _ => rfl)

private lemma tsum_ef_weighted_identity (h : HeightOneSpectrum (𝓞 K) → ℝ≥0∞) :
    ∑' w' : HeightOneSpectrum (𝓞 L),
        (height_one_spectrum_log_sum_gaussian_theta_transformations K w' : ℝ≥0∞) * h (HeightOneSpectrum.under (𝓞 K) w') =
      (finrank K L : ℝ≥0∞) * ∑' w, h w := by
  let π : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 K) := HeightOneSpectrum.under (𝓞 K)
  rw [← (Equiv.sigmaFiberEquiv π).tsum_eq, ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  let : Fintype {w' // π w' = w} := Fintype.ofEquiv _ (fiber_equiv_primes_over w).symm
  rw [tsum_fintype, ← sum_ef_equals_degree_gaussian_theta_transformations (L := L) w, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w' _ => ?_
  simp only [Equiv.sigmaFiberEquiv_apply]
  rw [show HeightOneSpectrum.under (𝓞 K) w'.1 = w from w'.2]

private lemma nat_coe_ennreal_to_ereal_eq (n : ℕ) : ((n : ℝ≥0∞) : EReal) = ((n : ℝ) : EReal) := by
  rw [← ENNReal.ofReal_natCast, EReal.coe_ennreal_ofReal, max_eq_left (Nat.cast_nonneg _)]

theorem height_one_spectrum_fundamental_identity_gaussian_theta_transformations : sum_local_factor_scaling := by
  intro K L _ _ _ _ _ f f' hf'
  have hmul : ∀ (w' : HeightOneSpectrum (𝓞 L)) (x : EReal),
      (((height_one_spectrum_log_sum_gaussian_theta_transformations K w' : ℝ) : EReal) * x).toENNReal =
        (height_one_spectrum_log_sum_gaussian_theta_transformations K w' : ℝ≥0∞) * x.toENNReal := fun w' x => by
    rw [EReal.toENNReal_mul (EReal.coe_nonneg.2 (Nat.cast_nonneg _)), ← nat_coe_ennreal_to_ereal_eq,
      EReal.toENNReal_coe]
  have hpos : ∀ w' : HeightOneSpectrum (𝓞 L), (f' w').toENNReal =
      (height_one_spectrum_log_sum_gaussian_theta_transformations K w' : ℝ≥0∞) * (f (HeightOneSpectrum.under (𝓞 K) w')).toENNReal := fun w' => by
    rw [hf' (HeightOneSpectrum.under (𝓞 K) w') w' rfl]
    exact hmul w' _
  have hneg : ∀ w' : HeightOneSpectrum (𝓞 L), (-f' w').toENNReal =
      (height_one_spectrum_log_sum_gaussian_theta_transformations K w' : ℝ≥0∞) * (-f (HeightOneSpectrum.under (𝓞 K) w')).toENNReal := fun w' => by
    rw [hf' (HeightOneSpectrum.under (𝓞 K) w') w' rfl, ← mul_neg]
    exact hmul w' _
  rw [tsum_congr hpos, tsum_congr hneg, tsum_ef_weighted_identity (L := L) fun w => (f w).toENNReal,
    tsum_ef_weighted_identity (L := L) fun w => (-f w).toENNReal,
    EReal.coe_ennreal_mul, EReal.coe_ennreal_mul, nat_coe_ennreal_to_ereal_eq,
    EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.2 (Nat.cast_nonneg _)) (EReal.coe_ne_top _)]

end bounded_height_framework_2.gaussian_theta_transformations
