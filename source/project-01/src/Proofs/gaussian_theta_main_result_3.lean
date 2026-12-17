module
public import Proofs.different_ramification_bound

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField Module

theorem main_result_from_hypothesis_gaussian_theta_transformations (h : log_different_upper_bound) :
    discriminant_bound_with_ramified_primes := by
  intro D d
  refine ⟨Real.log D, ?_⟩
  intro F L _ _ _ _ _ _ hd hD S hS
  classical
  have h_ne_bot_4 : ∀ w ∈ S.filter (· ≠ ⊥), w ≠ ⊥ := fun w hw => (Finset.mem_filter.mp hw).2
  have h_prime_not_in : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S.filter (· ≠ ⊥) →
      Algebra.IsUnramifiedIn (𝓞 L) w := fun w hw kernel_nonzero hnot =>
    hS w hw kernel_nonzero (fun hmem => hnot (Finset.mem_filter.mpr ⟨hmem, kernel_nonzero⟩))
  have key := h F L (S.filter (· ≠ ⊥)) h_ne_bot_4 h_prime_not_in
  have hsum : ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun w _ _ => Real.log_natCast_nonneg _)
  have h_aux_3 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hn : 0 < finrank F L := Module.finrank_pos
  have h_g_bound_2 : 0 < finrank ℚ F := Module.finrank_pos
  have hN : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot))
  have hDF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have finrank_mul_eq : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have discr_abs_eq : |(discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) * |(discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, h_aux_3]
    push_cast
    ring
  have h_log_discr : Real.log |(discr L : ℝ)| = Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      + finrank F L * Real.log |(discr F : ℝ)| := by
    rw [discr_abs_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have log_le_log_height : Real.log (finrank F L) ≤ Real.log D :=
    Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hD)
  rw [finrank_mul_eq] at key
  push_cast at key
  rw [h_log_discr, finrank_mul_eq]
  push_cast
  have finrank_pos_4 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast h_g_bound_2
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  have exp_nilpotent_intertiner : (Real.log |(discr F : ℝ)| / finrank ℚ F +
      1 / (finrank ℚ F : ℝ) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + Real.log D) *
        ((finrank ℚ F : ℝ) * finrank F L) =
      finrank F L * Real.log |(discr F : ℝ)| + finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w)
        + (finrank ℚ F : ℝ) * finrank F L * Real.log D := by
    field_simp
  rw [exp_nilpotent_intertiner]
  have h1 : (finrank ℚ F : ℝ) * finrank F L * Real.log (finrank F L) ≤
      (finrank ℚ F : ℝ) * finrank F L * Real.log D :=
    mul_le_mul_of_nonneg_left log_le_log_height (by positivity)
  have h2 : (finrank F L : ℝ) * ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    mul_le_mul_of_nonneg_left hsum hn'.le
  linarith

theorem main_result_from_multiple_hypotheses (h₁ : trace_congruence_mod_prime_power_gaussian_theta_transformations) (h₂ : trace_divisibility_via_different_gaussian_theta_transformations_3)
    (h₃ : ramification_comap_bound_gaussian_theta_transformations_2) (h₄ : ramification_factorization_existence_gaussian_theta_transformations_2) (h₅ : different_bound_from_lemmas)
    (h₆ : log_different_bound_from_divisibility_gaussian_theta_transformations_3) (h₇ : log_bound_from_different_divisibility) : discriminant_bound_with_ramified_primes :=
  main_result_from_hypothesis_gaussian_theta_transformations (h₇ (h₆ (h₅ h₁ h₂ h₃ h₄)))

end bounded_height_framework_2.gaussian_theta_transformations
