module
public import Proofs.discriminant_height_bounds_3
public import Proofs.discriminant_ramified_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open NumberField IsDedekindDomain Module

private lemma discriminant_bound_unramified_primes (D : ℕ) (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (hD : finrank F L ≤ D)
    (S : Finset (Ideal (𝓞 F)))
    (hS : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S → Algebra.IsUnramifiedIn (𝓞 L) w) :
    Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      Real.log |(discr F : ℝ)| / finrank ℚ F +
        (1 / (finrank ℚ F : ℝ)) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + Real.log D := by
  classical
  have h : log_different_upper_bound := log_bound_from_different_divisibility_result (log_different_bound_from_divisibility_gaussian_theta_transformations_2
    (different_bound_from_trace_ramification trace_congruence_mod_prime_power_holds trace_divisibility_via_different_gaussian_theta_transformations_2
      ramification_comap_bound_gaussian_theta_transformations_3 ramification_factorization_existence_gaussian_theta_transformations_3))
  have h_ne_bot_2 : ∀ w ∈ S.filter (· ≠ ⊥), w ≠ ⊥ := fun w hw => (Finset.mem_filter.mp hw).2
  have h_prime_not_in : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S.filter (· ≠ ⊥) →
      Algebra.IsUnramifiedIn (𝓞 L) w := fun w hw kernel_nonzero hnot =>
    hS w hw kernel_nonzero (fun hmem => hnot (Finset.mem_filter.mpr ⟨hmem, kernel_nonzero⟩))
  have key := h F L (S.filter (· ≠ ⊥)) h_ne_bot_2 h_prime_not_in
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
  have finrank_pos_5 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast h_g_bound_2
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

theorem log_factorial_discriminant_bound_main : height_discriminant_degree_bounds.log_factorial_discriminant_bound := by
  intro D d K L _ _ hKL _ hL S hS
  change _ ≤ _ + height_discriminant_degree_bounds.two_log_factorial D
  rw [height_discriminant_degree_bounds.two_log_factorial]
  obtain ⟨L', existence_n_tau, _, h_deriv_degree_le, hstab, hfix⟩ := galois_extension_with_bounded_degree_exists K L hKL
  have : NumberField L' := { }
  have log_upper_bound : K ≤ L' := hKL.trans existence_n_tau
  obtain ⟨T, hT, log_norm_bound⟩ := main_theorem_gaussian_theta_transformations_10 K D.factorial D.factorial_ne_zero
  let : Algebra K L' := (IntermediateField.inclusion log_upper_bound).toRingHom.toAlgebra
  have : IsGalois K L' := galois_extension_from_stability K L' log_upper_bound hstab
  have : IsScalarTower ℚ K L' := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have abs_norm_pos_4 : 0 < finrank ℚ K := Module.finrank_pos
  have h_finrank_bound_4 : finrank K L' ≤ D.factorial := by
    have h := Module.finrank_mul_finrank ℚ K L'
    have h1 : finrank K L' ≤ finrank ℚ L' := by
      rw [← h]
      exact Nat.le_mul_of_pos_left _ abs_norm_pos_4
    exact h1.trans (h_deriv_degree_le.trans (Nat.factorial_le hL))
  classical
  have hunr : ∀ w : Ideal (𝓞 K), w.IsPrime → w ≠ ⊥ → w ∉ (S ∪ T).image (·.asIdeal) →
      Algebra.IsUnramifiedIn (𝓞 L') w := by
    intro w hw kernel_nonzero hnot
    let v : HeightOneSpectrum (𝓞 K) := ⟨w, hw, kernel_nonzero⟩
    have h_mem_set_5 : v ∉ S := fun boolean_component_weight => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_left _ boolean_component_weight, rfl⟩)
    have h_intro_68 : v ∉ T := fun boolean_component_weight => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_right _ boolean_component_weight, rfl⟩)
    have h_denominator_one : ((D.factorial : ℕ) : 𝓞 K) ∉ v.asIdeal := fun h => h_intro_68 (hT v h)
    exact unramified_in_statement_gaussian_theta_transformations_2 K L' log_upper_bound hstab v (hfix v (hS v h_mem_set_5 h_denominator_one))
  have key := discriminant_bound_unramified_primes D.factorial K L' h_finrank_bound_4 ((S ∪ T).image (·.asIdeal)) hunr
  have h_sum_log_bound : ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) :=
    Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _
  have log_absnorm_sum : ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_union_inter]
    have : 0 ≤ ∑ v ∈ S ∩ T, Real.log (Ideal.absNorm v.asIdeal) :=
      Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    linarith
  have hmono : Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      Real.log |(discr L' : ℝ)| / finrank ℚ L' := by
    let : Algebra L L' := (IntermediateField.inclusion existence_n_tau).toRingHom.toAlgebra
    exact discriminant_ratio_monotone L L'
  have hKr : (0 : ℝ) < finrank ℚ K := by exact_mod_cast abs_norm_pos_4
  have hT' : (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      Real.log D.factorial := by
    rw [one_div_mul_eq_div, div_le_iff₀ hKr]
    linarith
  have hsplit : (1 / (finrank ℚ K : ℝ)) *
      ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h_sum_log_bound.trans log_absnorm_sum) (by positivity)
  have h_submodule_pow_le : height_one_spectrum_log_sum_gaussian_theta_transformations K S = Real.log |(discr K : ℝ)| / finrank ℚ K +
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [height_one_spectrum_log_sum_gaussian_theta_transformations]
    field_simp
    ring
  linarith

end bounded_height_framework.gaussian_theta_transformations
