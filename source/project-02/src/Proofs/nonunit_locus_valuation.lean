module
public import Proofs.kahler_differential_scheme_2

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open NumberField IsDedekindDomain Module

section

attribute [-instance] V_structure.charZero_instance_V_K

section Field

variable {K : Type} [Field K] [NumberField K]

private def nonunit_locus (y : K) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | v.valuation K y ≠ 1 ∨ v.valuation K (y - 1) ≠ 1}

private theorem nonunit_height_one_finite {y : K} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | v.valuation K y ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 K) y).union
    (HeightOneSpectrum.Support.finite (𝓞 K) y⁻¹)).subset fun v frame_derivative_formula => ?_
  rcases (show v.valuation K y ≠ 1 from frame_derivative_formula).lt_or_gt with h | h
  · right
    change 1 < v.valuation K y⁻¹
    rw [map_inv₀]
    exact one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy), h⟩
  · exact Or.inl h

private theorem nonunit_locus_finite {y : K} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    (nonunit_locus y).Finite :=
  ((nonunit_height_one_finite hy0).union (nonunit_height_one_finite (sub_ne_zero.2 hy1))).subset
    fun _ frame_derivative_formula => frame_derivative_formula

private theorem log_abs_value_as_sum_of_prime_logs {y : K} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    diophantine_approximation_height_bounds.normalized_varying_places_height y = (∑ v ∈ (nonunit_locus_finite hy0 hy1).toFinset,
      Real.log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ K := by
  unfold diophantine_approximation_height_bounds.normalized_varying_places_height
  rw [← finsum_mem_eq_finite_toFinset_sum _ (nonunit_locus_finite hy0 hy1)]
  rfl

private theorem sum_log_norm_bound_discriminant {T : Finset (HeightOneSpectrum (𝓞 K))} {I : Ideal (𝓞 K)}
    (hI : I ≠ ⊥) {e : HeightOneSpectrum (𝓞 K) → ℕ} (h : ∀ v ∈ T, v.asIdeal ^ e v ∣ I) :
    ∑ v ∈ T, (e v : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      Real.log (Ideal.absNorm I : ℝ) := by
  have hdvd : ∏ v ∈ T, v.asIdeal ^ e v ∣ I := Finset.prod_dvd_of_coprime
    (fun v _ w _ kernel_nonzero => HeightOneSpectrum.isCoprime_pow_of_ne v w kernel_nonzero _ _) h
  have hpos : ∀ v : HeightOneSpectrum (𝓞 K), (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))
  have abs_norm_pos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hI)
  have hle : ((Ideal.absNorm (∏ v ∈ T, v.asIdeal ^ e v) : ℕ) : ℝ) ≤ Ideal.absNorm I := by
    exact_mod_cast Nat.le_of_dvd abs_norm_pos (map_dvd Ideal.absNorm hdvd)
  rw [map_prod] at hle
  simp only [map_pow] at hle
  push_cast at hle
  refine le_trans (le_of_eq ?_)
    (Real.log_le_log (Finset.prod_pos fun v _ => pow_pos (hpos v) _) hle)
  rw [Real.log_prod fun v _ => (pow_pos (hpos v) _).ne']
  simp only [Real.log_pow]

end Field

variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]

private theorem valuation_trivial_iff_under (w : HeightOneSpectrum (𝓞 F)) (y : L) :
    w.valuation F (algebraMap L F y) = 1 ↔ (w.under (𝓞 L)).valuation L y = 1 := by
  have : w.asIdeal.LiesOver (w.under (𝓞 L)).asIdeal := ⟨rfl⟩
  have he := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal
    (w.under (𝓞 L)).ne_bot
  rw [← HeightOneSpectrum.valuation_liesOver F (w.under (𝓞 L)) w y]
  refine ⟨fun h => ?_, fun h => by rw [h, one_pow]⟩
  by_contra kernel_nonzero
  rcases Ne.lt_or_gt kernel_nonzero with hlt | hgt
  · exact (ne_of_lt ((pow_lt_one_iff he).2 hlt)) h
  · exact (ne_of_gt ((one_lt_pow_iff he).2 hgt)) h

private theorem membership_in_unit_ball_iff_under (w : HeightOneSpectrum (𝓞 F)) (x : L) :
    w ∈ nonunit_locus (algebraMap L F x) ↔ w.under (𝓞 L) ∈ nonunit_locus x := by
  simp only [nonunit_locus, Set.mem_ofPred_eq]
  rw [show algebraMap L F x - 1 = algebraMap L F (x - 1) by simp]
  simp only [ne_eq, valuation_trivial_iff_under]

private theorem log_absnorm_equals_inertia_times_log_under (w : HeightOneSpectrum (𝓞 F)) :
    Real.log (Ideal.absNorm w.asIdeal : ℝ) =
      w.asIdeal.inertiaDeg (𝓞 L) * Real.log (Ideal.absNorm (w.under (𝓞 L)).asIdeal : ℝ) := by
  have := w.isPrime
  have : w.asIdeal.LiesOver (w.under (𝓞 L)).asIdeal := ⟨rfl⟩
  rw [← Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 L)).asIdeal w.asIdeal]
  push_cast
  rw [Real.log_pow]

private theorem fundamental_identity_deg (v : HeightOneSpectrum (𝓞 L))
    (T : Finset (HeightOneSpectrum (𝓞 F))) (h : ∀ w, w ∈ T ↔ w.under (𝓞 L) = v) :
    ∑ w ∈ T, w.asIdeal.ramificationIdx (𝓞 L) * w.asIdeal.inertiaDeg (𝓞 L) = finrank L F := by
  have := v.isMaximal
  have := Fintype.ofFinite (v.asIdeal.primesOver (𝓞 F))
  rw [IsFractionRing.finrank_eq (𝓞 L) L (𝓞 F) F,
    ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 F)]
  refine Finset.sum_bij (fun w hw => ⟨w.asIdeal, w.isPrime, ⟨by rw [← (h w).1 hw]; rfl⟩⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun w _ w' _ e => HeightOneSpectrum.ext (congrArg Subtype.val e)) ?_ fun _ _ => rfl
  rintro ⟨q, hq, hqv⟩ -
  exact ⟨⟨q, hq, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot q⟩,
    (h _).2 (HeightOneSpectrum.ext hqv.over.symm), rfl⟩

private theorem prime_pow_e_minus_one_divs_different (w : HeightOneSpectrum (𝓞 F)) :
    w.asIdeal ^ (w.asIdeal.ramificationIdx (𝓞 L) - 1) ∣ differentIdeal (𝓞 L) (𝓞 F) := by
  have := w.isPrime
  have := (w.under (𝓞 L)).isMaximal
  have : w.asIdeal.LiesOver (w.under (𝓞 L)).asIdeal := ⟨rfl⟩
  refine pow_sub_one_dvd_differentIdeal (𝓞 L) (p := (w.under (𝓞 L)).asIdeal) _ _
    (w.under (𝓞 L)).ne_bot (Ideal.dvd_iff_le.2 ?_)
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w.under (𝓞 L)).ne_bot]
  exact Ideal.le_pow_ramificationIdx'

private theorem degree_times_sum_log_absnorm_le_sum_plus_log_different (S : Finset (HeightOneSpectrum (𝓞 L)))
    (T : Finset (HeightOneSpectrum (𝓞 F))) (h : ∀ w, w ∈ T ↔ w.under (𝓞 L) ∈ S) :
    (finrank L F : ℝ) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal : ℝ) +
        Real.log (Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 F)) : ℝ) := by
  classical
  have hmaps : ∀ w ∈ T, w.under (𝓞 L) ∈ S := fun w => (h w).1
  have he : ∀ w : HeightOneSpectrum (𝓞 F), 1 ≤ w.asIdeal.ramificationIdx (𝓞 L) := fun w =>
    have := w.isPrime
    Ideal.ramificationIdx_pos _ _
  have hsum : ∑ w ∈ T, (w.asIdeal.ramificationIdx (𝓞 L) : ℝ) *
      Real.log (Ideal.absNorm w.asIdeal : ℝ) =
      (finrank L F : ℝ) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v frame_derivative_formula => ?_
    have last_component_3 : ∀ w, w ∈ T.filter (fun w => w.under (𝓞 L) = v) ↔ w.under (𝓞 L) = v :=
      fun w => by
        rw [Finset.mem_filter]
        exact ⟨fun hw => hw.2, fun hw => ⟨(h w).2 (hw ▸ frame_derivative_formula), hw⟩⟩
    rw [← fundamental_identity_deg v _ last_component_3]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [log_absnorm_equals_inertia_times_log_under (L := L) w, (Finset.mem_filter.1 hw).2, mul_assoc]
  have hdiff := sum_log_norm_bound_discriminant (T := T) (I := differentIdeal (𝓞 L) (𝓞 F))
    differentIdeal_ne_bot (e := fun w => w.asIdeal.ramificationIdx (𝓞 L) - 1)
    (fun w _ => prime_pow_e_minus_one_divs_different w)
  have hsplit : ∑ w ∈ T, (w.asIdeal.ramificationIdx (𝓞 L) : ℝ) *
      Real.log (Ideal.absNorm w.asIdeal : ℝ) =
      ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal : ℝ) +
        ∑ w ∈ T, ((w.asIdeal.ramificationIdx (𝓞 L) - 1 : ℕ) : ℝ) *
          Real.log (Ideal.absNorm w.asIdeal : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Nat.cast_sub (he w)]
    push_cast
    ring
  linarith

private theorem log_discriminant_formula :
    Real.log |(discr F : ℝ)| = Real.log (Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 F)) : ℝ) +
      finrank L F * Real.log |(discr L : ℝ)| := by
  have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow L (𝓞 L) F (𝓞 F)
  have hD : Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 F)) ≠ 0 :=
    mt Ideal.absNorm_eq_zero_iff.1 differentIdeal_ne_bot
  have hR : ((discr F).natAbs : ℝ) = (Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 F)) : ℝ) *
      ((discr L).natAbs : ℝ) ^ finrank L F := by exact_mod_cast h
  rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at hR
  rw [hR, Real.log_mul (by exact_mod_cast hD) (pow_ne_zero _ (by simpa using discr_ne_zero L)),
    Real.log_pow]

theorem height_discriminant_monotone_in_extension_kahler_differential_scheme_theory_3 : height_discriminant_monotone_in_extension_kahler_differential_scheme_theory_2 := by
  intro L F _ _ _ _ _ x hx0 hx1
  classical
  have hy0 : algebraMap L F x ≠ 0 := (map_ne_zero _).2 hx0
  have hy1 : algebraMap L F x ≠ 1 := by
    rwa [ne_eq, map_eq_one_iff _ (algebraMap L F).injective]
  have hT : ∀ w, w ∈ (nonunit_locus_finite hy0 hy1).toFinset ↔
      w.under (𝓞 L) ∈ (nonunit_locus_finite hx0 hx1).toFinset := fun w => by
    simp only [Set.Finite.mem_toFinset, membership_in_unit_ball_iff_under]
  have key := degree_times_sum_log_absnorm_le_sum_plus_log_different _ _ hT
  rw [log_abs_value_as_sum_of_prime_logs hx0 hx1, log_abs_value_as_sum_of_prime_logs hy0 hy1, log_discriminant_formula (L := L) (F := F),
    ← Module.finrank_mul_finrank ℚ L F]
  set A := ∑ v ∈ (nonunit_locus_finite hx0 hx1).toFinset,
    Real.log (Ideal.absNorm v.asIdeal : ℝ)
  set B := ∑ w ∈ (nonunit_locus_finite hy0 hy1).toFinset,
    Real.log (Ideal.absNorm w.asIdeal : ℝ)
  have hd : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hn : (0 : ℝ) < finrank L F := by exact_mod_cast Module.finrank_pos
  push_cast
  rw [← add_div, ← add_div, div_le_div_iff₀ hd (mul_pos hd hn)]
  nlinarith [mul_le_mul_of_nonneg_left key hd.le]

end

end bounded_height_framework.V.extended_scheme_height_properties
