module
public import Proofs.valuation_height_properties

@[expose] public section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain diophantine_approximation_height_bounds Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

omit [NumberField F] in
private theorem fiber_finite_height_one (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 L) |
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal}.Finite := by
  have is_unit_preserved_under_ring_map : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥ := by
    rw [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
    exact v.ne_bot
  refine (Ideal.finite_factors is_unit_preserved_under_ring_map).subset fun w hw => ?_
  simp only [Set.mem_ofPred_eq] at hw ⊢
  rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, hw]

omit [NumberField F] in
private theorem finite_union_finite_fibers (S : Finset (HeightOneSpectrum (𝓞 F))) :
    {w : HeightOneSpectrum (𝓞 L) |
      ∃ v ∈ S, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal}.Finite := by
  refine (S.finite_toSet.biUnion fun v _ => fiber_finite_height_one (L := L) v).subset fun w hw => ?_
  obtain ⟨v, boolean_component_weight, h⟩ := hw
  exact Set.mem_biUnion boolean_component_weight h

private noncomputable def derivative_region (w : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 F) where
  asIdeal := w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := Ideal.IsIntegral.under_ne_bot (𝓞 F) w.ne_bot

private theorem algebra_map_valuation_is_one (w : HeightOneSpectrum (𝓞 L)) (x : F) :
    w.valuation L (algebraMap F L x) =
      (derivative_region (F := F) w).valuation F x ^ (derivative_region (F := F) w).asIdeal.ramificationIdx' w.asIdeal := by
  have : w.asIdeal.LiesOver (derivative_region (F := F) w).asIdeal := ⟨rfl⟩
  exact (HeightOneSpectrum.valuation_liesOver L (derivative_region w) w x).symm

private theorem sum_log_abs_norm_bound_valuation_height_bounds_5 (T : Finset (HeightOneSpectrum (𝓞 L)))
    (v : HeightOneSpectrum (𝓞 F))
    (hT : ∀ w ∈ T, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) :
    ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal : ℝ) ≤
      finrank F L * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  classical
  have hdvd : ∏ w ∈ T, w.asIdeal ∣ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) := by
    rw [← Finset.prod_image (f := fun I => I) fun a _ b _ h => HeightOneSpectrum.ext h]
    refine Finset.prod_primes_dvd _ ?_ ?_
    · simp only [Finset.mem_image]
      rintro _ ⟨w, -, rfl⟩
      exact w.prime
    · simp only [Finset.mem_image]
      rintro _ ⟨w, hw, rfl⟩
      rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, hT w hw]
  have hpos : ∀ w ∈ T, (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w _ => by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot)
  have hle : ∏ w ∈ T, Ideal.absNorm w.asIdeal ≤ Ideal.absNorm v.asIdeal ^ finrank F L := by
    refine Nat.le_of_dvd
      (pow_pos (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)) _) ?_
    have := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
    rwa [map_prod, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L] at this
  rw [← Real.log_prod fun w hw => (hpos w hw).ne', ← Real.log_pow]
  exact Real.log_le_log (Finset.prod_pos hpos) (by exact_mod_cast hle)

open Classical in
noncomputable def primes_over_finite_set_valuation_height_bounds_5 (L : Type) [Field L] [NumberField L] [Algebra F L]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Finset (HeightOneSpectrum (𝓞 L)) :=
  if h : {w : HeightOneSpectrum (𝓞 L) |
      ∃ v ∈ S, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal}.Finite then h.toFinset else ∅

omit [NumberField F] in
theorem mem_primes_over_iff {S : Finset (HeightOneSpectrum (𝓞 F))} {w : HeightOneSpectrum (𝓞 L)} :
    w ∈ primes_over_finite_set_valuation_height_bounds_5 L S ↔ ∃ v ∈ S, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal := by
  simp [primes_over_finite_set_valuation_height_bounds_5, finite_union_finite_fibers S]

omit [NumberField F] in
private theorem not_in_primes_over_implies_not_in_S {S : Finset (HeightOneSpectrum (𝓞 F))} {w : HeightOneSpectrum (𝓞 L)}
    (hw : w ∉ primes_over_finite_set_valuation_height_bounds_5 L S) : derivative_region w ∉ S :=
  fun h => hw (mem_primes_over_iff.mpr ⟨derivative_region w, h, rfl⟩)

theorem card_primes_over_le_card_S (S : Finset (HeightOneSpectrum (𝓞 F))) :
    sum_log_abs_norm_valuation_height_bounds_5 (primes_over_finite_set_valuation_height_bounds_5 L S) ≤ sum_log_abs_norm_valuation_height_bounds_5 S := by
  classical
  have key : ∑ w ∈ primes_over_finite_set_valuation_height_bounds_5 L S, Real.log (Ideal.absNorm w.asIdeal : ℝ) ≤
      finrank F L * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    have hmaps : ∀ w ∈ primes_over_finite_set_valuation_height_bounds_5 L S,
        w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) ∈ S.image (·.asIdeal) := by
      intro w hw
      obtain ⟨v, boolean_component_weight, h⟩ := mem_primes_over_iff.mp hw
      exact Finset.mem_image.mpr ⟨v, boolean_component_weight, h.symm⟩
    rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmaps,
      Finset.sum_image fun a _ b _ h => HeightOneSpectrum.ext h]
    exact Finset.sum_le_sum fun v _ =>
      sum_log_abs_norm_bound_valuation_height_bounds_5 _ v fun w hw => (Finset.mem_filter.mp hw).2
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h_norm_bound_2 : (0 : ℝ) < finrank F L := by exact_mod_cast finrank_pos
  have hL : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    rw [← finrank_mul_finrank ℚ F L]
    push_cast
    rfl
  unfold sum_log_abs_norm_valuation_height_bounds_5
  rw [hL, div_le_div_iff₀ (mul_pos hF h_norm_bound_2) hF]
  nlinarith [key]

theorem integral_outside_set.preserved_under_extension_valuation_height_bounds_5_4 {S : Finset (HeightOneSpectrum (𝓞 F))} {x : F}
    (h : integral_outside_set S x) : integral_outside_set (primes_over_finite_set_valuation_height_bounds_5 L S) (algebraMap F L x) := by
  intro w hw
  rw [algebra_map_valuation_is_one]
  exact pow_le_one₀ zero_le (h _ (not_in_primes_over_implies_not_in_S hw))

theorem unit_outside_set.preserved_under_extension_valuation_height_bounds_5_4 {S : Finset (HeightOneSpectrum (𝓞 F))} {x : F}
    (h : unit_outside_set S x) : unit_outside_set (primes_over_finite_set_valuation_height_bounds_5 L S) (algebraMap F L x) := by
  refine ⟨(map_ne_zero _).mpr h.1, fun w hw => ?_⟩
  rw [algebra_map_valuation_is_one, h.2 _ (not_in_primes_over_implies_not_in_S hw), one_pow]

theorem rth_power_unit_outside_set.preserved_under_extension_valuation_height_bounds_5_4 {S : Finset (HeightOneSpectrum (𝓞 F))} {r : ℕ} {x : F}
    (h : rth_power_unit_outside_set S r x) : rth_power_unit_outside_set (primes_over_finite_set_valuation_height_bounds_5 L S) r (algebraMap F L x) := by
  intro w hw
  obtain ⟨y, hy0, hy⟩ := h _ (not_in_primes_over_implies_not_in_S hw)
  refine ⟨Algebra.algebraMap F L y, (map_ne_zero _).mpr hy0, ?_⟩
  rw [← map_pow, ← map_div₀, algebra_map_valuation_is_one, hy, one_pow]

end valuation_height_bounds_4
