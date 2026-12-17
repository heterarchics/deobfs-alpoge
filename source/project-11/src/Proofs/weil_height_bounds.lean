import Proofs.weil_height_norm_bounds
import Proofs.abc_height_conjecture
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace multivariate_polynomial_homogeneous.weil_height_bounds_2

open NumberField Module IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

open Classical in
private theorem log_ratio_sum_over_height_one (x : F) {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 → v ∈ T) :
    finrank ℚ F * diophantine_approximation_height_bounds.normalized_varying_places_height x = ∑ v ∈ T,
      if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
        Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0 := by
  rw [diophantine_approximation_height_bounds.normalized_varying_places_height, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne'),
    finsum_congr fun v ↦ finsum_eq_if]
  refine finsum_eq_sum_of_support_subset _ fun v boolean_component_weight ↦ hT v ?_
  by_contra hb
  exact boolean_component_weight (by simp only [hb, ↓reduceIte])

open Classical in
private theorem height_upper_bound_by_primes {y : 𝓞 F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, y ∈ v.asIdeal → v ∈ T) :
    ideal_log_abs_norm_weil_height_bounds (Ideal.span {y}) ≤
      ∑ v ∈ T, if y ∈ v.asIdeal then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0 := by
  rw [← Finset.sum_filter, ideal_log_abs_norm_weil_height_bounds, ← Finset.sum_image (g := HeightOneSpectrum.asIdeal)
    (f := fun P ↦ Real.log (Ideal.absNorm P : ℝ)) fun v _ w _ h ↦ HeightOneSpectrum.ext h]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun P hP ↦ ?_) fun _ _ _ ↦
    Real.log_natCast_nonneg _
  rw [Multiset.mem_toFinset] at hP
  have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  have hy := Ideal.dvd_span_singleton.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
  exact Finset.mem_image.2
    ⟨⟨P, Ideal.isPrime_of_prime hp, hp.ne_zero⟩, Finset.mem_filter.2 ⟨hT _ hy, hy⟩, rfl⟩

open Classical in
private theorem prime_sum_le_ideal_log_norm {I : Ideal (𝓞 F)} (hI : I ≠ ⊥)
    (T : Finset (HeightOneSpectrum (𝓞 F))) {p : HeightOneSpectrum (𝓞 F) → Prop}
    (hp : ∀ v, p v → I ≤ v.asIdeal) :
    ∑ v ∈ T, (if p v then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
      Real.log (Ideal.absNorm I : ℝ) := by
  have hpos : ∀ v ∈ T.filter p, (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v _ ↦
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))
  have hdvd : ∏ v ∈ T.filter p, v.asIdeal ∣ I :=
    Finset.prod_dvd_of_coprime (fun v _ w _ hvw ↦ Ideal.isCoprime_iff_sup_eq.2
      (Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal
        fun h ↦ hvw (HeightOneSpectrum.ext h)))
      fun v boolean_component_weight ↦ Ideal.dvd_iff_le.2 (hp v (Finset.mem_filter.1 boolean_component_weight).2)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hI))
    (map_dvd Ideal.absNorm hdvd)
  rw [map_prod] at hle
  rw [← Finset.sum_filter, ← Real.log_prod fun v boolean_component_weight ↦ (hpos v boolean_component_weight).ne']
  exact Real.log_le_log (Finset.prod_pos hpos) (by exact_mod_cast hle)

private theorem valuation_quotient_unit_criteria (v : HeightOneSpectrum (𝓞 F)) {a c : 𝓞 F}
    (hc : c ≠ 0) :
    (v.valuation F ((a : F) / c) = 1 ↔ v.valuation F (a : F) = v.valuation F (c : F)) ∧
    (v.valuation F ((a : F) / c - 1) = 1 ↔
      v.valuation F ((c - a : 𝓞 F) : F) = v.valuation F (c : F)) := by
  have hc' : (c : F) ≠ 0 := by exact_mod_cast hc
  have hc0 : v.valuation F (c : F) ≠ 0 := (Valuation.ne_zero_iff _).2 hc'
  have e : (a : F) / c - 1 = -(((c - a : 𝓞 F) : F) / c) := by
    push_cast
    field_simp
    ring
  rw [e, Valuation.map_neg, map_div₀, map_div₀, div_eq_one_iff_eq hc0, div_eq_one_iff_eq hc0]
  exact ⟨Iff.rfl, Iff.rfl⟩

private theorem valuation_eq_one_iff_unit_in_int_valuation (v : HeightOneSpectrum (𝓞 F)) (y : 𝓞 F) :
    v.valuation F (y : F) = 1 ↔ y ∉ v.asIdeal :=
  v.valuation_eq_one_iff_notMem

private theorem nonunit_valuation_implies_divisibility {v : HeightOneSpectrum (𝓞 F)} {a c : 𝓞 F}
    (hc : c ≠ 0)
    (h : v.valuation F ((a : F) / c) ≠ 1 ∨ v.valuation F ((a : F) / c - 1) ≠ 1) :
    a * (c - a) * c ∈ v.asIdeal := by
  by_contra hn
  simp only [v.isPrime.mul_mem_iff_mem_or_mem, not_or] at hn
  obtain ⟨⟨ha, hb⟩, hc'⟩ := hn
  rw [Ne, Ne, (valuation_quotient_unit_criteria (a := a) v hc).1, (valuation_quotient_unit_criteria v hc).2,
    (valuation_eq_one_iff_unit_in_int_valuation v a).2 ha, (valuation_eq_one_iff_unit_in_int_valuation v _).2 hb,
    (valuation_eq_one_iff_unit_in_int_valuation v c).2 hc'] at h
  simp at h

private theorem valuation_inequality_from_ideal_disjointness (v : HeightOneSpectrum (𝓞 F)) {y c : 𝓞 F}
    (h : y ∈ v.asIdeal ↔ c ∉ v.asIdeal) : v.valuation F (y : F) ≠ v.valuation F (c : F) := by
  intro e
  have hy := valuation_eq_one_iff_unit_in_int_valuation v y
  rw [e, valuation_eq_one_iff_unit_in_int_valuation] at hy
  tauto

theorem height_sum_inequality_weil_height_bounds {F : Type} [Field F] [NumberField F] (a c : 𝓞 F) (ha : a ≠ 0)
    (hc : c ≠ 0) (hca : c - a ≠ 0) :
    ideal_log_abs_norm_weil_height_bounds (Ideal.span {a}) + ideal_log_abs_norm_weil_height_bounds (Ideal.span {c - a}) + ideal_log_abs_norm_weil_height_bounds (Ideal.span {c}) ≤
      finrank ℚ F * diophantine_approximation_height_bounds.normalized_varying_places_height ((a : F) / c) +
        3 * Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) := by
  classical
  have hI : (Ideal.span {a * (c - a) * c} : Ideal (𝓞 F)) ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.1 (mul_ne_zero (mul_ne_zero ha hca) hc)
  set T := (Ideal.finite_factors hI).toFinset
  have hT : ∀ v : HeightOneSpectrum (𝓞 F), a * (c - a) * c ∈ v.asIdeal → v ∈ T := fun v boolean_component_weight ↦
    (Set.Finite.mem_toFinset _).2 (Ideal.dvd_span_singleton.2 boolean_component_weight)
  have left_kernel_of_one_minus_eps : (Ideal.span {a, c} : Ideal (𝓞 F)) ≠ ⊥ := fun h ↦
    hc (Ideal.span_eq_bot.1 h c (by simp))
  have hle := prime_sum_le_ideal_log_norm left_kernel_of_one_minus_eps T (p := fun v ↦ a ∈ v.asIdeal ∧ c ∈ v.asIdeal)
    fun v h ↦ Ideal.span_le.2 (by simp [Set.insert_subset_iff, h.1, h.2])
  rw [log_ratio_sum_over_height_one _ fun v h ↦ hT v (nonunit_valuation_implies_divisibility hc h)]
  have h1 := height_upper_bound_by_primes (y := a) (T := T) fun v h ↦
    hT v (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_right _ h))
  have h2 := height_upper_bound_by_primes (y := c - a) (T := T) fun v h ↦
    hT v (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_left _ h))
  have h3 := height_upper_bound_by_primes (y := c) (T := T) fun v h ↦ hT v (v.asIdeal.mul_mem_left _ h)
  refine (add_le_add (add_le_add h1 h2) h3).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (by norm_num))).trans' ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hw : 0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
  have ht_result : (a ∈ v.asIdeal ↔ c ∉ v.asIdeal) ∨ (c - a ∈ v.asIdeal ∧ c ∉ v.asIdeal) →
      v.valuation F ((a : F) / c) ≠ 1 ∨ v.valuation F ((a : F) / c - 1) ≠ 1 := by
    rw [Ne, Ne, (valuation_quotient_unit_criteria (a := a) v hc).1, (valuation_quotient_unit_criteria v hc).2]
    exact Or.imp (valuation_inequality_from_ideal_disjointness v) fun h ↦
      valuation_inequality_from_ideal_disjointness v (iff_of_true h.1 h.2)
  by_cases hac : a ∈ v.asIdeal ∧ c ∈ v.asIdeal
  · split_ifs <;> linarith
  simp only [hac, ↓reduceIte, mul_zero, add_zero]
  by_cases ha' : a ∈ v.asIdeal
  · have hc' : c ∉ v.asIdeal := fun h ↦ hac ⟨ha', h⟩
    have hb' : c - a ∉ v.asIdeal := fun h ↦ hc' (by simpa using v.asIdeal.add_mem h ha')
    simp only [ha', hb', hc', ht_result (.inl (iff_of_true ha' hc')), ↓reduceIte]
    linarith
  by_cases hc' : c ∈ v.asIdeal
  · have hb' : c - a ∉ v.asIdeal := fun h ↦ ha' (by simpa using v.asIdeal.sub_mem hc' h)
    simp only [ha', hb', hc', ht_result (.inl (iff_of_false ha' (not_not.2 hc'))), ↓reduceIte]
    linarith
  by_cases hb' : c - a ∈ v.asIdeal
  · simp only [ha', hb', hc', ht_result (.inr ⟨hb', hc'⟩), ↓reduceIte]
    linarith
  · simp only [ha', hb', hc', ↓reduceIte]
    split_ifs <;> linarith

end multivariate_polynomial_homogeneous.weil_height_bounds_2
