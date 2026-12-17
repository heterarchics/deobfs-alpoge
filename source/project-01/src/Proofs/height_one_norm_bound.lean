module
public import Proofs.height_discriminant_bounds

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain Module

variable {K : Type} [Field K] [NumberField K]

private lemma height_one_spectrum_finite {y : 𝓞 K} (hy : y ≠ 0) :
    {w : HeightOneSpectrum (𝓞 K) | y ∈ w.asIdeal}.Finite := by
  have h : (Ideal.span {y} : Ideal (𝓞 K)) ≠ 0 := mt Ideal.span_singleton_eq_bot.1 hy
  exact (Ideal.finite_factors h).subset fun w hw => Ideal.dvd_span_singleton.2 hw

private lemma abs_norm_of_span_natural (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 K)}) = n ^ finrank ℚ K := by
  rw [Ideal.absNorm_span_singleton]
  have e : ((n : 𝓞 K)) = algebraMap ℤ (𝓞 K) (n : ℤ) := by simp
  rw [e, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]

private lemma sum_absNorm_bound_by_degree {y : 𝓞 K} (hy : y ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ w ∈ T, y ∈ w.asIdeal) :
    ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal) ≤
      Real.log (Ideal.absNorm (Ideal.span {y}) : ℝ) := by
  have h0 : ∀ {J : Ideal (𝓞 K)}, J ≠ ⊥ → Ideal.absNorm J ≠ 0 := fun left_kernel_of_one_minus_eps =>
    mt Ideal.absNorm_eq_zero_iff.1 left_kernel_of_one_minus_eps
  have hI : (Ideal.span {y} : Ideal (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hy
  have h1 : ∏ w ∈ T, w.asIdeal ∣ Ideal.span {y} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ ne => v.isCoprime_of_ne w ne)
      fun w hw => Ideal.dvd_span_singleton.2 (hT w hw)
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero (h0 hI)) (map_dvd Ideal.absNorm h1)
  rw [map_prod] at h2
  have h3 : ∀ w ∈ T, (0 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := fun w _ =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (h0 w.ne_bot))
  rw [← Real.log_prod fun w hw => (h3 w hw).ne']
  exact Real.log_le_log (Finset.prod_pos h3) (by exact_mod_cast h2)

theorem main_theorem_gaussian_theta_transformations_10 : norm_sum_bound_statement := by
  intro K _ _ n hn
  have hy : (n : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hf := height_one_spectrum_finite hy
  refine ⟨hf.toFinset, fun w hw => hf.mem_toFinset.2 hw, ?_⟩
  refine (sum_absNorm_bound_by_degree hy _ fun w hw => hf.mem_toFinset.1 hw).trans_eq ?_
  rw [abs_norm_of_span_natural, Nat.cast_pow, Real.log_pow]

end bounded_height_framework_2.gaussian_theta_transformations
