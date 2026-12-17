module
public import Proofs.abelian_height_morphism

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain Module UniqueFactorizationMonoid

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

theorem discriminant_bound_from_implication_chain : implication_chain_discriminant := by
  intro hT D d
  obtain ⟨C₀, hC₀⟩ := hT D d
  refine ⟨D * d * (|C₀| + Real.log D.factorial), ?_⟩
  intro K L _ _ _ _ _ _ hd hD S hS
  set T := (normalizedFactors (Ideal.span {((D.factorial : ℕ) : 𝓞 K)})).toFinset
  set S' := S.image (·.asIdeal) ∪ T
  have hunr : ∀ w : Ideal (𝓞 K), w.IsPrime → w ≠ ⊥ → w ∉ S' →
      Algebra.IsUnramifiedIn (𝓞 L) w := by
    intro w hw hw0 w_in_s
    exact hS ⟨w, hw, hw0⟩ (fun h => w_in_s (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ h)))
      (fun h => w_in_s (Finset.mem_union_right _ (prime_factor_in_normalized_factors
        (by exact_mod_cast (Nat.factorial_pos D).ne') hw hw0 h)))
  have h := hC₀ K L hd hD S' hunr
  have finrank_pos_5 : (0 : ℝ) < d := by
    rw [← hd]; exact_mod_cast finrank_pos
  have hnpos : (0 : ℝ) < finrank K L := by exact_mod_cast finrank_pos
  have h_aux_3 : (finrank ℚ L : ℝ) = d * finrank K L := by
    rw [← Module.finrank_mul_finrank ℚ K L, hd]; push_cast; ring
  rw [h_aux_3, hd, div_le_iff₀ (mul_pos finrank_pos_5 hnpos)] at h
  have nonvanishing_log_representation : ∀ w : Ideal (𝓞 K), 0 ≤ Real.log (Ideal.absNorm w) := fun w =>
    Real.log_natCast_nonneg _
  have himage : ∑ w ∈ S.image (·.asIdeal), Real.log (Ideal.absNorm w) =
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) :=
    Finset.sum_image fun x _ y _ hxy => HeightOneSpectrum.ext hxy
  have hunion : ∑ w ∈ S', Real.log (Ideal.absNorm w) ≤
      ∑ w ∈ S.image (·.asIdeal), Real.log (Ideal.absNorm w) +
        ∑ w ∈ T, Real.log (Ideal.absNorm w) := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun w _ => nonvanishing_log_representation w)
  have log_norm_bound_2 := log_norm_bound_of_normalized_factors (K := K) D.factorial (Nat.factorial_pos D)
  rw [hd] at log_norm_bound_2
  set n : ℝ := (finrank K L : ℝ)
  set A := Real.log |(discr K : ℝ)|
  set σ := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal)
  set σ' := ∑ w ∈ S', Real.log (Ideal.absNorm w)
  set ℓ := Real.log (D.factorial : ℝ)
  have hσ' : σ' ≤ σ + d * ℓ := by linarith
  have hℓ : 0 ≤ ℓ := Real.log_natCast_nonneg _
  have h_n_le_d : n ≤ D := Nat.cast_le.mpr hD
  have h1 : (A / d + 1 / d * σ' + C₀) * (d * n) = n * A + n * σ' + d * n * C₀ := by
    field_simp
  have h2 : n * σ' ≤ n * (σ + d * ℓ) := mul_le_mul_of_nonneg_left hσ' hnpos.le
  have h3 : n * d * (C₀ + ℓ) ≤ n * d * (|C₀| + ℓ) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self C₀]) (by positivity)
  have h4 : n * d * (|C₀| + ℓ) ≤ D * d * (|C₀| + ℓ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_n_le_d finrank_pos_5.le) (by positivity)
  rw [h1] at h
  linarith

end bounded_height_framework_2.gaussian_theta_transformations
