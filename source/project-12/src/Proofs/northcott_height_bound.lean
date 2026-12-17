module
public import Proofs.vojta_height_conjectures

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

variable {F : Type} [Field F] [NumberField F]

theorem finite_valuations_lt_one {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite := by
  refine (HeightOneSpectrum.Support.finite (𝓞 F) y⁻¹).subset fun v boolean_component_weight => ?_
  exact ((v.valuation F).val_lt_one_iff hy).1 boolean_component_weight

theorem finite_valuations_gt_one (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F x}.Finite :=
  HeightOneSpectrum.Support.finite (𝓞 F) x

theorem finite_primes_containing_element_valuation_height_bounds_5 {n : ℕ} (hn : n ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | (n : 𝓞 F) ∈ v.asIdeal}.Finite := by
  refine (finite_valuations_lt_one (y := ((n : 𝓞 F) : F)) ?_).subset fun v boolean_component_weight => ?_
  · exact_mod_cast hn
  · exact (v.valuation_lt_one_iff_mem (K := F) _).2 boolean_component_weight

theorem sum_log_norm_subadditive_valuation_height_bounds_5 {P Q R : HeightOneSpectrum (𝓞 F) → Prop}
    (hQ : {v | Q v}.Finite) (hR : {v | R v}.Finite) (h : ∀ v, P v → Q v ∨ R v) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), log (Ideal.absNorm v.asIdeal)) ≤
      (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : Q v), log (Ideal.absNorm v.asIdeal)) +
        ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : R v), log (Ideal.absNorm v.asIdeal) := by
  classical
  have hP : {v | P v}.Finite := (hQ.union hR).subset fun v boolean_component_weight => h v boolean_component_weight
  have hl : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
    fun v => log_natCast_nonneg _
  change (∑ᶠ v ∈ {v | P v}, _) ≤ (∑ᶠ v ∈ {v | Q v}, _) + ∑ᶠ v ∈ {v | R v}, _
  rw [finsum_mem_eq_finite_toFinset_sum _ hP, finsum_mem_eq_finite_toFinset_sum _ hQ,
    finsum_mem_eq_finite_toFinset_sum _ hR, ← Finset.sum_union_inter]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hl v)
    (Finset.sum_nonneg fun v _ => hl v)
  intro v boolean_component_weight
  simpa [Finset.mem_union] using h v (by simpa using boolean_component_weight)

theorem height_bound_by_sum_of_log_abs_norms (morphism_evaluation_at_points : finite_height_le_height) (x : F) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x), log (Ideal.absNorm v.asIdeal)) /
      finrank ℚ F ≤ ht x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [ht, Height.logHeight₁_zero]
  have h := morphism_evaluation_at_points F x⁻¹ (inv_ne_zero hx)
  rw [finite_height_of_element, ht, Height.logHeight₁_inv] at h
  rw [ht]
  convert h using 3
  funext v
  rw [(v.valuation F).one_lt_val_iff hx]

private lemma valuation_of_rational_bounded_by_one (v : HeightOneSpectrum (𝓞 F)) {q : ℚ} (hq : (q.den : 𝓞 F) ∉ v.asIdeal) :
    v.valuation F (algebraMap ℚ F q) ≤ 1 := by
  have hd : v.valuation F (algebraMap (𝓞 F) F q.den) = 1 := v.valuation_eq_one_iff_notMem.2 hq
  have e : algebraMap ℚ F q = algebraMap (𝓞 F) F q.num / algebraMap (𝓞 F) F q.den := by
    simp [Rat.cast_def]
  rw [e, map_div₀, hd, div_one]
  exact v.valuation_le_one _

theorem poly_cleared_bounded_valuation (P : ℚ[X]) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x P) ≤ 1 := by
  classical
  refine ⟨∏ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).den,
    Finset.prod_ne_zero_iff.2 fun i _ => (P.coeff i).den_nz, fun F _ _ x v hn hx => ?_⟩
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  have hden : ((P.coeff i).den : 𝓞 F) ∉ v.asIdeal := fun h => hn <| by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j => (P.coeff j).den) hi
    rw [hm, Nat.cast_mul]
    exact v.asIdeal.mul_mem_right _ h
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (valuation_of_rational_bounded_by_one v hden) (pow_le_one' hx i)

theorem northcott_height_bound_valuation_height_bounds_5 (hH : height_of_rational_function_bounded) {q : ℚ[X]} (hq : q ≠ 0) :
    ∃ H : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : F), aeval x q = 0 → ht x ≤ H := by
  obtain ⟨c, hc⟩ := hH q 1 isCoprime_one_right
  refine ⟨c, fun F _ _ x hx => ?_⟩
  have h := hc F x (by simp)
  have zero_character_bounded_denominator : q.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at hx
    exact hq (by rw [eq_C_of_natDegree_eq_zero h0, (map_eq_zero_iff _ (algebraMap ℚ F).injective).1 hx,
      C_0])
  have h_approx_bound_10 : 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h0 : ht (0 : F) = 0 := by simp [ht, Height.logHeight₁_zero]
  simp only [hx, map_one, div_one, h0, natDegree_one, Nat.zero_le, max_eq_left, zero_sub, abs_neg] at h
  calc ht x ≤ q.natDegree * ht x :=
        le_mul_of_one_le_left h_approx_bound_10 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 zero_character_bounded_denominator)
    _ ≤ |q.natDegree * ht x| := le_abs_self _
    _ ≤ c := h

end valuation_height_bounds_4
