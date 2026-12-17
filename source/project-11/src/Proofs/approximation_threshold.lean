import Proofs.siegel_lemma_data_setup

noncomputable section
namespace multivariate_polynomial_homogeneous
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

def approx_monotone_in_threshold : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (m m' : ℝ)
  (q q' : Nat.Primes → Prop), S.def_finite_exception_set m q → m ≤ m' → (∀ P ∈ S.prime_count_in_range, q P → q' P) →
  S.def_finite_exception_set m' q'

def approx_additive : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (m m' : ℝ)
  (q q' : Nat.Primes → Prop), S.def_finite_exception_set m q → S.def_finite_exception_set m' q' →
  S.def_finite_exception_set (m + m') fun P => q P ∧ q' P

def approx_finite_intersection : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n)
  {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.def_finite_exception_set m (r i)) →
  S.def_finite_exception_set (s.card * m) fun P => ∀ i ∈ s, r i P

def approx_nonempty_below_card_multivariate_polynomial_homogeneous_2 : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (m : ℝ)
  (q : Nat.Primes → Prop), S.def_finite_exception_set m q → m < S.prime_count_in_range.card → ∃ P ∈ S.prime_count_in_range, q P

def approx_trivial_zero_multivariate_polynomial_homogeneous_2 : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n)
  (q : Nat.Primes → Prop), (∀ P ∈ S.prime_count_in_range, q P) → S.def_finite_exception_set 0 q

def approx_from_weighted_log_sum_multivariate_polynomial_homogeneous_2 : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n)
  (f : Nat.Primes → ℝ) (T ε : ℝ), (∀ P, 0 ≤ f P) → 0 < ε →
  (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.def_finite_exception_set (2 * T / ε) fun P => f P ≤ ε

def approx_from_integer_bound : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (u : ℤ)
  (T : ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.def_finite_exception_set (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

theorem approx_monotone_in_threshold_proof : approx_monotone_in_threshold := by
  rintro A d n S m m' q q' ⟨B, hB, hq⟩ hm h_eq_q
  exact ⟨B, hB.trans hm, fun P hP theta_in_nonunits => h_eq_q P hP (hq P hP theta_in_nonunits)⟩

theorem approx_additive_proof : approx_additive := by
  rintro A d n S m m' q q' ⟨B, hB, hq⟩ ⟨B', hB', hq'⟩
  refine ⟨B ∪ B', ?_, fun P hP theta_in_nonunits => ?_⟩
  · have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := mod_cast Finset.card_union_le B B'
    linarith
  · rw [Finset.mem_union, not_or] at theta_in_nonunits
    exact ⟨hq P hP theta_in_nonunits.1, hq' P hP theta_in_nonunits.2⟩

theorem approx_finite_intersection_proof : approx_finite_intersection := by
  intro A d n S ι s m r h
  choose! B hB hr using h
  refine ⟨s.biUnion B, ?_, fun P hP theta_in_nonunits i hi =>
    hr i hi P hP fun hPi => theta_in_nonunits (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
  calc ((s.biUnion B).card : ℝ) ≤ ∑ i ∈ s, ((B i).card : ℝ) := mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hB
    _ = s.card * m := by rw [Finset.sum_const, nsmul_eq_mul]

theorem approx_nonempty_below_card_multivariate_polynomial_homogeneous_3 : approx_nonempty_below_card_multivariate_polynomial_homogeneous_2 := by
  rintro A d n S m q ⟨B, hB, hq⟩ hm
  have hlt : B.card < S.prime_count_in_range.card := mod_cast hB.trans_lt hm
  obtain ⟨P, hP, theta_in_nonunits⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨P, hP, hq P hP theta_in_nonunits⟩

theorem approx_trivial_zero_multivariate_polynomial_homogeneous_3 : approx_trivial_zero_multivariate_polynomial_homogeneous_2 :=
  fun _S _q h => ⟨∅, by simp, fun P hP _ => h P hP⟩

private theorem large_weight_count_bound (s : Finset Nat.Primes) (f : Nat.Primes → ℝ)
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ} (hε : 0 < ε)
    (h : ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) :
    ((s.filter fun P => ε < f P).card : ℝ) ≤ 2 * T / ε := by
  rw [le_div_iff₀ hε]
  have hsum : (s.filter fun P => ε < f P).card • (ε / 2) ≤
      ∑ P ∈ s.filter fun P => ε < f P, f P * Real.log (P : ℕ) :=
    Finset.card_nsmul_le_sum _ _ _ fun P hP => by
      have := entropy_decomposition_determinant.measure_minkowski_constructions.def_finite_exception_set.log_prime_at_least_half_prime_log_partition_bounds_2 P.2
      have hP := (Finset.mem_filter.1 hP).2
      nlinarith
  have hsub : ∑ P ∈ s.filter fun P => ε < f P, f P * Real.log (P : ℕ) ≤
      ∑ P ∈ s, f P * Real.log (P : ℕ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
      mul_nonneg (hf P) (Real.log_natCast_nonneg _)
  rw [nsmul_eq_mul] at hsum
  linarith

theorem approx_from_weighted_log_sum_multivariate_polynomial_homogeneous_3 : approx_from_weighted_log_sum_multivariate_polynomial_homogeneous_2 := by
  intro A d n S f T ε hf hε hT
  exact ⟨S.prime_count_in_range.filter fun P => ε < f P,
    large_weight_count_bound S.prime_count_in_range f hf hε (hT S.prime_count_in_range),
    fun P hP theta_in_nonunits => not_lt.1 fun h => theta_in_nonunits (Finset.mem_filter.2 ⟨hP, h⟩)⟩

theorem approx_from_integer_bound_trivial : approx_from_integer_bound := by
  intro A d n S u T hu hu_basis
  refine ⟨S.prime_count_in_range.filter fun P => ((P : ℕ) : ℤ) ∣ u, ?_, fun P hP theta_in_nonunits => ?_⟩
  · have hc : (S.prime_count_in_range.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u).card ≤
        u.natAbs.primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) (fun P hP => ?_)
        fun _ _ _ _ h => Subtype.ext h
      exact Nat.mem_primeFactors.2 ⟨P.2, Int.natCast_dvd.1 (Finset.mem_filter.1 hP).2,
        Int.natAbs_ne_zero.2 hu⟩
    exact (Nat.cast_le.2 hc).trans (entropy_decomposition_determinant.measure_minkowski_constructions.def_finite_exception_set.prime_factors_card_le_log hu hu_basis)
  · have hnd : ¬ ((P : ℕ) : ℤ) ∣ u := fun h => theta_in_nonunits (Finset.mem_filter.2 ⟨hP, h⟩)
    refine ⟨hnd, ?_⟩
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 P.2).coprime_iff_not_dvd.2 hnd).pow_left

end multivariate_polynomial_homogeneous
