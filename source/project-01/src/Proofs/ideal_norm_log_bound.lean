module

public import Proofs.ideal_norm_height_bounds

public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds
open NumberField Ideal

namespace abs_norm_bounds

variable {F : Type} [Field F] [NumberField F]

theorem abs_norm_ge_one (w : FinitePlace F) : (1 : ℝ) ≤ (absNorm w.maximalIdeal.asIdeal : ℝ) := by
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le

theorem log_abs_norm_inequality (w : FinitePlace F) {I : Ideal (𝓞 F)} {y : 𝓞 F} (hy : y ∈ I) (hy0 : y ≠ 0) :
    Real.log ((absNorm w.maximalIdeal.asIdeal : ℝ) ^ multiplicity w.maximalIdeal.asIdeal I) ≤
      -Real.log (w (y : F)) := by
  have h_deformation : span {y} ≠ ⊥ := mt Submodule.span_singleton_eq_bot.mp hy0
  have house_one_le_one_house_function_and_theta_polynomials := FinitePlace.apply_mul_absNorm_pow_eq_one w hy0
  have hN := abs_norm_ge_one w
  have hmul : multiplicity w.maximalIdeal.asIdeal I ≤ multiplicity w.maximalIdeal.asIdeal (span {y}) := by
    have hfin : FiniteMultiplicity w.maximalIdeal.asIdeal (span {y}) :=
      FiniteMultiplicity.of_prime_left w.maximalIdeal.prime h_deformation
    refine hfin.le_multiplicity_of_pow_dvd ((pow_multiplicity_dvd _ _).trans ?_)
    exact Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr hy)
  have hneg : -Real.log (w (y : F)) =
      Real.log ((absNorm w.maximalIdeal.asIdeal : ℝ) ^ multiplicity w.maximalIdeal.asIdeal (span {y})) := by
    rw [← Real.log_inv, eq_inv_of_mul_eq_one_right house_one_le_one_house_function_and_theta_polynomials]
  rw [hneg]
  exact Real.log_le_log (pow_pos (lt_of_lt_of_le one_pos hN) _) (pow_le_pow_right₀ hN hmul)

theorem abs_norm_factorization {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    (absNorm I : ℝ) = ∏ᶠ w : FinitePlace F,
      (absNorm w.maximalIdeal.asIdeal : ℝ) ^ multiplicity w.maximalIdeal.asIdeal I := by
  conv_lhs => rw [← FinitePlace.finprod_finitePlace_pow_multiplicity hI]
  have h := ((Nat.castRingHom ℝ).toMonoidHom.comp absNorm.toMonoidHom).map_finprod
    (FinitePlace.hasFiniteMulSupport_fun_pow_multiplicity hI id)
  simpa using h

end abs_norm_bounds

open abs_norm_bounds in
theorem ideal_norm_log_bound_ideal_norm_height_bounds_3 : abs_norm_bounds := by
  intro F φ _ _ _ I x hx b
  rcases eq_or_ne I ⊥ with rfl | hI
  · rw [absNorm_bot, Nat.cast_zero, Real.log_zero, ← finsum_neg_distrib]
    exact finsum_nonneg fun w => absurd ((Submodule.mem_bot _).mp (hx (b w)).1) (hx (b w)).2
  rw [abs_norm_factorization hI,
    Real.log_finprod fun w => pow_pos (lt_of_lt_of_le one_pos (abs_norm_ge_one w)) _, ← finsum_neg_distrib]
  refine finsum_le_finsum ?_ ?_ fun w => log_abs_norm_inequality w (hx (b w)).1 (hx (b w)).2
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport_fun_pow_multiplicity hI
      fun J => (absNorm J : ℝ)) fun w hw h => hw ?_
    simp [h]
  · refine Set.Finite.subset (Set.finite_iUnion fun f => FinitePlace.hasFiniteMulSupport_int (hx f).2)
      fun w hw => Set.mem_iUnion.mpr ⟨b w, fun h => hw ?_⟩
    simp [h]

end bounded_height_framework_2.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds
