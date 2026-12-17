module
public import Proofs.minkowski_depth_limits

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
namespace mirror_pair_structure

theorem prime_divisor_iff_mem_prime_factors {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ support_function_set m ↔ (ℓ : ℕ) ∈ m.primeFactors :=
  Finset.mem_subtype

theorem prime_factors_of_prime (ℓ : Nat.Primes) : support_function_set ℓ = {ℓ} := by
  ext q
  rw [prime_divisor_iff_mem_prime_factors, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact ⟨fun e => Subtype.ext e, fun e => e ▸ rfl⟩

theorem log_prime_factors_sum_equals_log_squarefree {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ support_function_set m, Real.log ℓ = Real.log m := by
  have hm : m ≠ 0 := by rintro rfl; exact not_squarefree_zero h
  refine (Finset.sum_subtype_eq_sum_filter (s := m.primeFactors) (fun p : ℕ => Real.log p)).trans ?_
  rw [Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp,
    ← Real.log_prod fun p hp => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors hp).ne',
    ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree h]

theorem product_of_primes_is_squarefree {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ P ∈ s, P.Prime := fun P hP => h P (Finset.mem_insert_of_mem hP)
    have hcop : a.Coprime (∏ P ∈ s, P) := Nat.Coprime.prod_right fun P hP =>
      (Nat.coprime_primes (h a (Finset.mem_insert_self a s)) (hs P hP)).2 fun e => ha (e ▸ hP)
    rw [Finset.prod_insert ha, Nat.squarefree_mul hcop]
    exact ⟨(h a (Finset.mem_insert_self a s)).prime.squarefree, ih hs⟩

variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)

abbrev scaled_module_map (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.family_of_points :=
  fun i ℓ => (S.A.pl ℓ).nonunit_iff_valuation_lt_one (((u i).factorization ℓ : ℝ≥0) • y i)

theorem tendsto_squared_distance {u : ℕ → ℕ} (h : (transcendental_witness.fin u).base_change_data R) {x z : S.X} {y y'} (hy : S.structure_lt_m y x.1)
    (hy' : S.structure_lt_m y' z.1) : Tendsto (S.weighted_distance_sum_witness_weighted_valuation u (S.scaled_module_map u y) (S.scaled_module_map u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin u)).ν x) ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin u)).ν z) ^ 2)) := by
  have L := S.finite_case_property h
  obtain ⟨hb, hx⟩ := L.homogeneous_eval_relation x y hy
  obtain ⟨hb', hz⟩ := L.homogeneous_eval_relation z y' hy'
  rw [hx, hz]
  exact L.map_dist_formula _ _ hb hb'

theorem explicit_formula_for_witness_weighted_valuation {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.weighted_distance_sum_witness_weighted_valuation u (S.scaled_module_map u y) (S.scaled_module_map u y') i =
      (∑ ℓ ∈ support_function_set (u i), Real.log ℓ * dist ((S.A.pl ℓ).nonunit_iff_valuation_lt_one (y i)) ((S.A.pl ℓ).nonunit_iff_valuation_lt_one (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  unfold weighted_distance_sum_witness_weighted_valuation scaled_module_map
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hf : (u i).factorization ℓ = 1 :=
    Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (prime_divisor_iff_mem_prime_factors.1 hℓ))
  simp [hf]

theorem dominant_prime_gives_upper_bound {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {h_prime : Nat.Primes} (hP : P i = h_prime) (supremum_bound : ∀ ℓ ∈ support_function_set (u i),
      dist ((S.A.pl ℓ).nonunit_iff_valuation_lt_one (y i)) ((S.A.pl ℓ).nonunit_iff_valuation_lt_one (y' i)) ≤ dist ((S.A.pl h_prime).nonunit_iff_valuation_lt_one (y i)) ((S.A.pl h_prime).nonunit_iff_valuation_lt_one (y' i))) :
    S.weighted_distance_sum_witness_weighted_valuation u (S.scaled_module_map u y) (S.scaled_module_map u y') i ≤ S.weighted_distance_sum_witness_weighted_valuation P (S.scaled_module_map P y) (S.scaled_module_map P y') i := by
  have hPi : Squarefree (P i) := hP ▸ h_prime.2.prime.squarefree
  rw [S.explicit_formula_for_witness_weighted_valuation h y y', S.explicit_formula_for_witness_weighted_valuation hPi y y', hP, prime_factors_of_prime, Finset.sum_singleton]
  have hl : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hl₀ : 0 < Real.log (h_prime : ℕ) := Real.log_pos (by exact_mod_cast h_prime.2.one_lt)
  have hsum : ∑ ℓ ∈ support_function_set (u i), Real.log ℓ * dist ((S.A.pl ℓ).nonunit_iff_valuation_lt_one (y i)) ((S.A.pl ℓ).nonunit_iff_valuation_lt_one (y' i)) ^ 2 ≤
      Real.log (u i) * dist ((S.A.pl h_prime).nonunit_iff_valuation_lt_one (y i)) ((S.A.pl h_prime).nonunit_iff_valuation_lt_one (y' i)) ^ 2 := by
    rw [← log_prime_factors_sum_equals_log_squarefree h, Finset.sum_mul]
    exact Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (supremum_bound ℓ hℓ) 2) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
  calc _ ≤ Real.log (u i) * dist ((S.A.pl h_prime).nonunit_iff_valuation_lt_one (y i)) ((S.A.pl h_prime).nonunit_iff_valuation_lt_one (y' i)) ^ 2 /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := div_le_div_of_nonneg_right hsum (mul_nonneg hl.le (sq_nonneg _))
    _ = _ := by rw [mul_div_mul_left _ _ hl.ne', mul_div_mul_left _ _ hl₀.ne']

theorem prime_selection_preserves_ultrafilter {u : ℕ → ℕ} (h : (transcendental_witness.fin u).base_change_data R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ support_function_set (u i)) : (transcendental_witness.fin fun i => (ℓ i : ℕ)).base_change_data R := by
  obtain ⟨h2, ⟨C, hC⟩, -⟩ := h
  refine ⟨Filter.Eventually.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun v boolean_component_weight => transcendental_witness.noConfusion boolean_component_weight⟩
  filter_upwards [hC, hℓ, h2] with i hi hl h2i
  have hu : (u i : ℕ) ≠ 0 := by change 2 ≤ u i at h2i; omega
  have hle : (ℓ i : ℕ) ≤ u i :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hu) (Nat.dvd_of_mem_primeFactors (prime_divisor_iff_mem_prime_factors.1 hl))
  change |(((u i : ℕ) : ℤ) : ℝ)| ≤ _ at hi
  change |((((ℓ i : ℕ)) : ℤ) : ℝ)| ≤ _
  rw [Int.cast_natCast, Nat.abs_cast] at hi ⊢
  exact le_trans (by exact_mod_cast hle) hi

theorem exists_prime_factor_dominating_distance_witness_weighted_valuation_3 {u : ℕ → ℕ} (h : (transcendental_witness.fin u).base_change_data R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin u)).ν x) ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin u)).ν z) ≤
        dist ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin P)).ν x) ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin P)).ν z) := by
  have key : ∀ i, ∃ h_prime : Nat.Primes, (support_function_set (u i)).Nonempty → h_prime ∈ support_function_set (u i) ∧ ∀ ℓ ∈ support_function_set (u i),
      dist ((S.A.pl ℓ).nonunit_iff_valuation_lt_one (S.rep x i)) ((S.A.pl ℓ).nonunit_iff_valuation_lt_one (S.rep z i)) ≤
        dist ((S.A.pl h_prime).nonunit_iff_valuation_lt_one (S.rep x i)) ((S.A.pl h_prime).nonunit_iff_valuation_lt_one (S.rep z i)) := by
    intro i
    by_cases hs : (support_function_set (u i)).Nonempty
    · obtain ⟨h_prime, hm, hmax⟩ := Finset.exists_max_image _
        (fun ℓ : Nat.Primes => dist ((S.A.pl ℓ).nonunit_iff_valuation_lt_one (S.rep x i)) ((S.A.pl ℓ).nonunit_iff_valuation_lt_one (S.rep z i))) hs
      exact ⟨h_prime, fun _ => ⟨hm, hmax⟩⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h' => absurd h' hs⟩
  choose ℓ hℓ using key
  have h2 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := h.1
  have kernel_nonzero : ∀ᶠ i in (R.U : Filter ℕ), (support_function_set (u i)).Nonempty := h2.mono fun i hi =>
    ⟨⟨(u i).minFac, Nat.minFac_prime (by omega)⟩,
      prime_divisor_iff_mem_prime_factors.2 (Nat.mem_primeFactors.2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩)⟩
  have hmem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ support_function_set (u i) := kernel_nonzero.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, hmem.mono fun i hi => prime_divisor_iff_mem_prime_factors.1 hi, ?_⟩
  have hle := le_of_tendsto_of_tendsto (S.tendsto_squared_distance h (S.rep_satisfies_relation x) (S.rep_satisfies_relation z))
    (S.tendsto_squared_distance (prime_selection_preserves_ultrafilter h hmem) (S.rep_satisfies_relation x) (S.rep_satisfies_relation z)) (by
      filter_upwards [h2, kernel_nonzero] with i hi hn
      exact S.dominant_prime_gives_upper_bound (sq i) hi rfl (hℓ i hn).2)
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hle

end mirror_pair_structure
end entropy_decomposition_determinant.measure_minkowski_constructions
