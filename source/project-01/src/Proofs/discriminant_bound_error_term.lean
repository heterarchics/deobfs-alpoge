module
public import Proofs.galois_degree_discriminant_bound
public import Proofs.discriminant_ramified_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain Module UniqueFactorizationMonoid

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

section section_scope_18

variable {K : Type} [Field K] [NumberField K]

private lemma prime_factor_in_normalized_factors {a : 𝓞 K} (ha : a ≠ 0) {w : Ideal (𝓞 K)}
    (hw : w.IsPrime) (hw0 : w ≠ ⊥) (haw : a ∈ w) :
    w ∈ (normalizedFactors (Ideal.span {a})).toFinset := by
  have h_deformation : Ideal.span {a} ≠ 0 := by
    rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hdvd : w ∣ Ideal.span {a} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr haw)
  obtain ⟨q, hq, hwq⟩ := exists_mem_normalizedFactors_of_dvd h_deformation
    (Ideal.prime_of_isPrime hw0 hw).irreducible hdvd
  rw [associated_iff_eq] at hwq
  rw [Multiset.mem_toFinset, hwq]
  exact hq

private lemma log_norm_bound_of_normalized_factors (n : ℕ) (hn : 0 < n) :
    ∑ w ∈ (normalizedFactors (Ideal.span {(n : 𝓞 K)})).toFinset,
        Real.log (Ideal.absNorm w) ≤ finrank ℚ K * Real.log n := by
  set T := (normalizedFactors (Ideal.span {(n : 𝓞 K)})).toFinset
  have h_deformation : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn.ne'
  have hnorm : Ideal.absNorm (Ideal.span {(n : 𝓞 K)}) = n ^ finrank ℚ K := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 K)),
      Algebra.norm_algebraMap, RingOfIntegers.rank]
    simp
  have H_product_rule : ∏ w ∈ T, w ∣ Ideal.span {(n : 𝓞 K)} := by
    have h1 : ∏ w ∈ T, w ∣ (normalizedFactors (Ideal.span {(n : 𝓞 K)})).prod :=
      Multiset.toFinset_prod_dvd_prod _
    rwa [(associated_iff_eq.mp (prod_normalizedFactors h_deformation))] at h1
  have hdvd : Ideal.absNorm (∏ w ∈ T, w) ∣ n ^ finrank ℚ K := hnorm ▸ map_dvd _ H_product_rule
  have hpos : 0 < Ideal.absNorm (∏ w ∈ T, w) :=
    Nat.pos_of_dvd_of_pos hdvd (pow_pos hn _)
  have kernel_nonzero : ∀ w ∈ T, (Ideal.absNorm w : ℝ) ≠ 0 := by
    intro w hw
    have h0 : ∏ w ∈ T, Ideal.absNorm w ≠ 0 := by rw [← map_prod]; exact hpos.ne'
    exact_mod_cast Finset.prod_ne_zero_iff.mp h0 w hw
  rw [← Real.log_prod kernel_nonzero, ← Real.log_pow, ← Nat.cast_prod, ← map_prod]
  apply Real.log_le_log (by exact_mod_cast hpos)
  exact_mod_cast Nat.le_of_dvd (pow_pos hn _) hdvd

end section_scope_18

theorem discriminant_bound_with_explicit_error_gaussian_theta_transformations : height_discriminant_degree_bounds.discriminant_bound_with_explicit_error_height_discriminant_degree_bounds := by
  intro D d K L _ _ _ _ _ _ hd hD S hS
  classical
  set T := (normalizedFactors (Ideal.span {((D.factorial : ℕ) : 𝓞 K)})).toFinset
  set S' := S.image (·.asIdeal) ∪ T
  have hunr : ∀ w : Ideal (𝓞 K), w.IsPrime → w ≠ ⊥ → w ∉ S' →
      Algebra.IsUnramifiedIn (𝓞 L) w := by
    intro w hw hw0 w_in_s
    exact hS ⟨w, hw, hw0⟩ (fun h => w_in_s (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ h)))
      (fun h => w_in_s (Finset.mem_union_right _ (prime_factor_in_normalized_factors
        (by exact_mod_cast (Nat.factorial_pos D).ne') hw hw0 h)))
  have h := discriminant_bound_unramified_primes D K L hD S' hunr
  have finrank_pos_5 : (0 : ℝ) < d := by
    rw [← hd]; exact_mod_cast finrank_pos
  have hnpos : (0 : ℝ) < finrank K L := by exact_mod_cast finrank_pos
  have h_aux_3 : (finrank ℚ L : ℝ) = d * finrank K L := by
    rw [← Module.finrank_mul_finrank ℚ K L, hd]; push_cast; ring
  rw [h_aux_3, hd, div_le_iff₀ (mul_pos finrank_pos_5 hnpos)] at h
  have nonvanishing_log_representation : ∀ w : Ideal (𝓞 K), 0 ≤ Real.log (Ideal.absNorm w) := fun w =>
    Real.log_natCast_nonneg _
  have hunion : ∑ w ∈ S', Real.log (Ideal.absNorm w) ≤
      ∑ w ∈ S.image (·.asIdeal), Real.log (Ideal.absNorm w) +
        ∑ w ∈ T, Real.log (Ideal.absNorm w) := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun w _ => nonvanishing_log_representation w)
  have himage : ∑ w ∈ S.image (·.asIdeal), Real.log (Ideal.absNorm w) =
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) :=
    Finset.sum_image fun x _ y _ hxy => HeightOneSpectrum.ext hxy
  have log_norm_bound_2 := log_norm_bound_of_normalized_factors (K := K) D.factorial (Nat.factorial_pos D)
  rw [hd] at log_norm_bound_2
  unfold height_discriminant_degree_bounds.discriminant_error_term
  set n : ℝ := (finrank K L : ℝ)
  set A := Real.log |(discr K : ℝ)|
  set σ := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal)
  set σ' := ∑ w ∈ S', Real.log (Ideal.absNorm w)
  set ℓ := Real.log (D.factorial : ℝ)
  set c := Real.log (D : ℝ)
  have hσ' : σ' ≤ σ + d * ℓ := by linarith
  have hℓ : 0 ≤ ℓ := Real.log_natCast_nonneg _
  have hc : 0 ≤ c := Real.log_natCast_nonneg _
  have h_n_le_d : n ≤ D := Nat.cast_le.mpr hD
  have h1 : (A / d + 1 / d * σ' + c) * (d * n) = n * A + n * σ' + d * n * c := by
    field_simp
  have h2 : n * σ' ≤ n * (σ + d * ℓ) := mul_le_mul_of_nonneg_left hσ' hnpos.le
  have h3 : n * d * (c + ℓ) ≤ D * d * (c + ℓ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_n_le_d finrank_pos_5.le) (by positivity)
  rw [h1] at h
  linarith

end bounded_height_framework_2.gaussian_theta_transformations
