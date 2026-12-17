import Proofs.discriminant_conductor_bound

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

open NumberField Height Module Polynomial

namespace different_ideal_norm_divisibility

open UniqueFactorizationMonoid

theorem prime_power_divides_ideal_iff_count {R : Type*} [CommRing R] [IsDedekindDomain R] {P I : Ideal R}
    (hP : Irreducible P) (hI : I ≠ ⊥) (k : ℕ) :
    P ^ k ∣ I ↔ k ≤ (normalizedFactors I).count P := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hP hI,
    normalize_eq, Nat.cast_le]

theorem ideal_divisibility_preserved_under_ring_map {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {I J : Ideal R} (h : I ∣ J) : I.map f ∣ J.map f := by
  obtain ⟨K, rfl⟩ := h
  exact ⟨K.map f, Ideal.map_mul _ _ _⟩

theorem different_ideal_factor_count_bound (hloc : gaussian_theta_transformations.different_not_divisible_by_prime_power_gaussian_theta_transformations) (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (S : Finset (Ideal (𝓞 F)))
    (P : Ideal (𝓞 L)) (hPprime : P.IsPrime) (h_ideal_neq : P ≠ ⊥) (w_in_s : P.under (𝓞 F) ∈ S)
    (hX : Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
      (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥) :
    (normalizedFactors (differentIdeal (𝓞 F) (𝓞 L))).count P + 1 ≤
      (normalizedFactors (Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
        (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)))).count P := by
  set f := algebraMap (𝓞 F) (𝓞 L)
  set n : ℕ := finrank F L
  set X : Ideal (𝓞 L) := Ideal.span {((n : ℕ) : 𝓞 L)} * (∏ w ∈ S, w).map f with h_ratio_quantity_eq
  have h_ne_bot : differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have hPirr : Irreducible P := (Ideal.prime_of_isPrime h_ideal_neq hPprime).irreducible
  set w := P.under (𝓞 F)
  have hw : w ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot h_ideal_neq
  have hinj : Function.Injective f := FaithfulSMul.algebraMap_injective _ _
  have quadratic_form_real_part_nonnegativity : ((n : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  set N : Ideal (𝓞 F) := Ideal.span {((n : ℕ) : 𝓞 F)}
  have hN : N ≠ ⊥ := (Ideal.span_singleton_eq_bot).not.mpr quadratic_form_real_part_nonnegativity
  have h_irreducible_7 : Irreducible w := (Ideal.prime_of_isPrime hw inferInstance).irreducible
  set c := (normalizedFactors N).count w
  have hc : w ^ c ∣ N := (prime_power_divides_ideal_iff_count h_irreducible_7 hN c).mpr le_rfl
  have hc1 : ¬ w ^ (c + 1) ∣ N := by
    rw [prime_power_divides_ideal_iff_count h_irreducible_7 hN]
    omega
  have hnj : ((n : ℕ) : 𝓞 F) ∉ w ^ (c + 1) := fun h ↦
    hc1 (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h))
  set Y := (w ^ (c + 1)).map f
  have hY : Y ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr (pow_ne_zero _ hw)
  set m := (normalizedFactors Y).count P
  have hm1 : P ^ m ∣ Y := (prime_power_divides_ideal_iff_count hPirr hY m).mpr le_rfl
  have exponential_inverse_for_level_two : ¬ P ^ (m + 1) ∣ Y := by
    rw [prime_power_divides_ideal_iff_count hPirr hY]
    omega
  have hnd := hloc F L P h_ideal_neq (c + 1) m hnj hm1 exponential_inverse_for_level_two
  rw [prime_power_divides_ideal_iff_count hPirr h_ne_bot] at hnd
  have h_deformation : Ideal.span {((n : ℕ) : 𝓞 L)} = N.map f := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hYX : Y ∣ X := by
    have hsplit : Y = (w ^ c).map f * w.map f := by
      simp only [Y, pow_succ, Ideal.map_mul]
    rw [hsplit, h_ratio_quantity_eq, h_deformation]
    exact mul_dvd_mul (ideal_divisibility_preserved_under_ring_map f hc) (ideal_divisibility_preserved_under_ring_map f (Finset.dvd_prod_of_mem _ w_in_s))
  have h_dvd_count := (prime_power_divides_ideal_iff_count hPirr hX m).mp (hm1.trans hYX)
  omega

theorem int_div_coe_div (hloc : gaussian_theta_transformations.different_not_divisible_by_prime_power_gaussian_theta_transformations) (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (S : Finset (Ideal (𝓞 F)))
    (T : Finset (Ideal (𝓞 L)))
    (hS : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S → Algebra.IsUnramifiedIn (𝓞 L) w)
    (hT : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥ ∧ P.under (𝓞 F) ∈ S) :
    differentIdeal (𝓞 F) (𝓞 L) * ∏ P ∈ T, P ∣
      Ideal.span {((finrank F L : ℕ) : 𝓞 L)} * (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)) := by
  classical
  set X : Ideal (𝓞 L) := Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
    (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)) with h_ratio_quantity_eq
  by_cases hX : X = ⊥
  · rw [hX, ← Ideal.zero_eq_bot]
    exact dvd_zero _
  have h_ne_bot : differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have all_prime : ∀ P ∈ T.val, Prime P := fun P hP ↦
    Ideal.prime_of_isPrime (hT P hP).2.1 (hT P hP).1
  have hPi : ∏ P ∈ T, P = T.val.prod := (Finset.prod_val T).symm
  have h_prod_ne_zero_2 : ∏ P ∈ T, P ≠ 0 := by
    rw [hPi]
    exact Multiset.prod_ne_zero_of_prime _ all_prime
  have bounded_integer_matrix_span : normalizedFactors (∏ P ∈ T, P) = T.val := by
    rw [hPi]
    exact normalizedFactors_prod_of_prime all_prime
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (mul_ne_zero h_ne_bot h_prod_ne_zero_2) hX,
    normalizedFactors_mul h_ne_bot h_prod_ne_zero_2, bounded_integer_matrix_span, Multiset.le_iff_count]
  intro P
  rw [Multiset.count_add]
  by_cases hP : P ∈ normalizedFactors (differentIdeal (𝓞 F) (𝓞 L)) ∨ P ∈ T
  · obtain ⟨hPp, h_ideal_neq, w_in_s⟩ : P.IsPrime ∧ P ≠ ⊥ ∧ P.under (𝓞 F) ∈ S := by
      rcases hP with hP | hP
      · have hPprime : Prime P := prime_of_normalized_factor P hP
        have h_ideal_neq : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors hP
        have : P.IsPrime := Ideal.isPrime_of_prime hPprime
        refine ⟨this, h_ideal_neq, ?_⟩
        by_contra w_in_s
        have hw : P.under (𝓞 F) ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot h_ideal_neq
        exact dvd_differentIdeal_iff.mp (dvd_of_mem_normalizedFactors hP)
          (hS _ inferInstance hw w_in_s P inferInstance inferInstance)
      · exact hT P hP
    have h1 := different_ideal_factor_count_bound hloc F L S P hPp h_ideal_neq w_in_s hX
    rw [← h_ratio_quantity_eq] at h1
    have h2 : T.val.count P ≤ 1 := Multiset.nodup_iff_count_le_one.mp T.nodup P
    omega
  · simp only [not_or] at hP
    rw [Multiset.count_eq_zero.mpr hP.1, Multiset.count_eq_zero.mpr (by simpa using hP.2)]
    simp

attribute [local instance] FractionRing.liftAlgebra in
theorem abs_norm_ideal_map (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (I : Ideal (𝓞 F)) :
    Ideal.absNorm (I.map (algebraMap (𝓞 F) (𝓞 L))) = Ideal.absNorm I ^ finrank F L := by
  rw [Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]

theorem abs_norm_scaled_product (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (S : Finset (Ideal (𝓞 F))) :
    Ideal.absNorm (Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
        (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L))) =
      finrank F L ^ finrank ℚ L * (∏ w ∈ S, Ideal.absNorm w) ^ finrank F L := by
  rw [map_mul, Ideal.absNorm_span_natCast, RingOfIntegers.rank, abs_norm_ideal_map, map_prod]

end different_ideal_norm_divisibility

theorem different_ideal_norm_divisibility : implication_chain_1_discriminant_height_main := by
  intro hloc tensor_add_subgroup_closure F L _ _ _ _ _ _ S h_finite_9 h_diff_det_hyp
  classical
  have support_finite_2 : (gen_set_at_j L S).Finite := (tensor_add_subgroup_closure.2.2.1 F L).2.1 S h_finite_9
  set S' : Finset (Ideal (𝓞 F)) := h_finite_9.toFinset.image (fun w ↦ w.maximalIdeal.asIdeal)
    with hS'
  set T : Finset (Ideal (𝓞 L)) := support_finite_2.toFinset.image (fun v ↦ v.maximalIdeal.asIdeal)
    with hT
  have hunr : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S' →
      Algebra.IsUnramifiedIn (𝓞 L) w := by
    intro w hw kernel_nonzero hnot
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨w, hw, kernel_nonzero⟩
    have frame_derivative_formula : (FinitePlace.mk v).maximalIdeal = v := FinitePlace.maximalIdeal_mk v
    have hmem : FinitePlace.mk v ∉ S := fun h ↦
      hnot (Finset.mem_image.mpr ⟨_, h_finite_9.mem_toFinset.mpr h, by rw [frame_derivative_formula]⟩)
    have := h_diff_det_hyp _ hmem
    rwa [frame_derivative_formula] at this
  have h_cd_positive : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥ ∧ P.under (𝓞 F) ∈ S' := by
    intro P hP
    obtain ⟨v, frame_derivative_formula, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨w, hw, hvw⟩ := support_finite_2.mem_toFinset.mp frame_derivative_formula
    refine ⟨v.maximalIdeal.isPrime, v.maximalIdeal.ne_bot, ?_⟩
    rw [hvw]
    exact Finset.mem_image.mpr ⟨w, h_finite_9.mem_toFinset.mpr hw, rfl⟩
  have alg_map_injective_3 : ∀ x ∈ h_finite_9.toFinset, ∀ y ∈ h_finite_9.toFinset,
      (fun w : FinitePlace F ↦ w.maximalIdeal.asIdeal) x =
        (fun w : FinitePlace F ↦ w.maximalIdeal.asIdeal) y → x = y := fun x _ y _ h ↦
    FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)
  have h_injective_9 : ∀ x ∈ support_finite_2.toFinset, ∀ y ∈ support_finite_2.toFinset,
      (fun w : FinitePlace L ↦ w.maximalIdeal.asIdeal) x =
        (fun w : FinitePlace L ↦ w.maximalIdeal.asIdeal) y → x = y := fun x _ y _ h ↦
    FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)
  have hpS : sum_log_abs_norm_places S = ∑ w ∈ S', Real.log (Ideal.absNorm w) := by
    rw [sum_log_abs_norm_places, finsum_mem_eq_finite_toFinset_sum _ h_finite_9, hS', Finset.sum_image alg_map_injective_3]
  have h_44 : sum_log_abs_norm_places (gen_set_at_j L S) = ∑ P ∈ T, Real.log (Ideal.absNorm P) := by
    rw [sum_log_abs_norm_places, finsum_mem_eq_finite_toFinset_sum _ support_finite_2, hT, Finset.sum_image h_injective_9]
  have h_ne_zero_8 : ∀ w ∈ S', (0 : ℝ) < Ideal.absNorm w := by
    intro w hw
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hw
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)
  have hq_inv : ∀ P ∈ T, (0 : ℝ) < Ideal.absNorm P := by
    intro P hP
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hP
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)
  have hdvd := different_ideal_norm_divisibility.int_div_coe_div hloc F L S' T hunr h_cd_positive
  have gauss_valuation_on_polynomials := map_dvd Ideal.absNorm hdvd
  rw [map_mul, different_ideal_norm_divisibility.abs_norm_scaled_product, map_prod] at gauss_valuation_on_polynomials
  have hn : 0 < finrank F L := finrank_pos
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  have hD : (0 : ℝ) < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) := by
    have := Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 L))
    exact_mod_cast Nat.pos_of_ne_zero this
  have h_forall_in_s : (0 : ℝ) < ∏ w ∈ S', (Ideal.absNorm w : ℝ) := Finset.prod_pos h_ne_zero_8
  have h_complement : (0 : ℝ) < ∏ P ∈ T, (Ideal.absNorm P : ℝ) := Finset.prod_pos hq_inv
  have hpos : (0 : ℝ) < (finrank F L : ℝ) ^ finrank ℚ L *
      (∏ w ∈ S', (Ideal.absNorm w : ℝ)) ^ finrank F L :=
    mul_pos (pow_pos hn' _) (pow_pos h_forall_in_s _)
  have hle : (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) *
      ∏ P ∈ T, (Ideal.absNorm P : ℝ) ≤
      (finrank F L : ℝ) ^ finrank ℚ L * (∏ w ∈ S', (Ideal.absNorm w : ℝ)) ^ finrank F L := by
    have := Nat.le_of_dvd (by exact_mod_cast hpos) gauss_valuation_on_polynomials
    exact_mod_cast this
  have key := Real.log_le_log (mul_pos hD h_complement) hle
  rw [Real.log_mul hD.ne' h_complement.ne', Real.log_prod (fun P hP ↦ (hq_inv P hP).ne'),
    Real.log_mul (pow_pos hn' _).ne' (pow_pos h_forall_in_s _).ne', Real.log_pow, Real.log_pow,
    Real.log_prod (fun w hw ↦ (h_ne_zero_8 w hw).ne')] at key
  have h_aux_3 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hDF : 0 < |(NumberField.discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have discr_abs_eq : |(NumberField.discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) *
        |(NumberField.discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, h_aux_3]
    push_cast
    ring
  have h_log_discr : Real.log |(NumberField.discr L : ℝ)| =
      Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L))) +
        finrank F L * Real.log |(NumberField.discr F : ℝ)| := by
    rw [discr_abs_eq, Real.log_mul hD.ne' (pow_pos hDF _).ne', Real.log_pow]
  rw [h_log_discr, hpS, h_44]
  linarith

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
