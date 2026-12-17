module

public import Proofs.ultrafilter_valuation_limits

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
namespace ramification_data_hahn_series_order_ramification

theorem prime_in_set_iff_prime_factor {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ support_function_set m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype

theorem prime_factors_singleton (ℓ : Nat.Primes) : support_function_set ℓ = {ℓ} := by
  ext mirror_pair_fn
  rw [prime_in_set_iff_prime_factor, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact Subtype.ext_iff.symm

theorem log_prime_factors_sum_eq_log {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ support_function_set m, Real.log ℓ = Real.log m := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p) (p := Nat.Prime)
    fun p hp => Nat.prime_of_mem_primeFactors hp
  refine e.trans ?_
  rw [← Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree h]

theorem product_of_primes_squarefree {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (h p hp) (h q hq)).2 ne))
    fun p hp => (h p hp).squarefree

variable {R : ultrafilter_growth_data} (S : ramification_data_hahn_series_order_ramification R)

abbrev scaled_module_map (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.complex_points_of_subalgebra :=
  fun i ℓ => (S.A.pl ℓ).scale_selection (((u i).factorization ℓ : ℝ≥0) • y i)

theorem tendsto_dist_squared {u : ℕ → ℕ} (h : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) {x z : S.X} {y y'} (hy : S.homogeneous_eval_membership_relation y x.1)
    (hy' : S.homogeneous_eval_membership_relation y' z.1) : Tendsto (S.weighted_distance_sum_witness_weighted_valuation u (S.scaled_module_map u y) (S.scaled_module_map u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.var_selector (.fin u)).ν x) ((S.var_selector (.fin u)).ν z) ^ 2)) := by
  obtain ⟨b, e⟩ := (S.finite_case_property h).homogeneous_eval_relation x y hy
  obtain ⟨b', e'⟩ := (S.finite_case_property h).homogeneous_eval_relation z y' hy'
  rw [e, e']
  exact (S.finite_case_property h).embed_pair_l2_distance _ _ b b'

theorem formula_witness_weighted_valuation_2 {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.weighted_distance_sum_witness_weighted_valuation u (S.scaled_module_map u y) (S.scaled_module_map u y') i =
      (∑ ℓ ∈ support_function_set (u i), Real.log ℓ * dist ((S.A.pl ℓ).scale_selection (y i)) ((S.A.pl ℓ).scale_selection (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  rw [weighted_distance_sum_witness_weighted_valuation]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  simp only [scaled_module_map, Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (prime_in_set_iff_prime_factor.1 hℓ)),
    Nat.cast_one, div_one, one_smul]

theorem max_prime_bound {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {h_prime : Nat.Primes} (hP : P i = h_prime) (supremum_bound : ∀ ℓ ∈ support_function_set (u i),
      dist ((S.A.pl ℓ).scale_selection (y i)) ((S.A.pl ℓ).scale_selection (y' i)) ≤ dist ((S.A.pl h_prime).scale_selection (y i)) ((S.A.pl h_prime).scale_selection (y' i))) :
    S.weighted_distance_sum_witness_weighted_valuation u (S.scaled_module_map u y) (S.scaled_module_map u y') i ≤ S.weighted_distance_sum_witness_weighted_valuation P (S.scaled_module_map P y) (S.scaled_module_map P y') i := by
  have hu : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hℓ : 0 < Real.log h_prime := Real.log_pos (by exact_mod_cast h_prime.2.one_lt)
  rw [S.formula_witness_weighted_valuation_2 h, S.formula_witness_weighted_valuation_2 (hP ▸ h_prime.2.squarefree), hP, prime_factors_singleton, Finset.sum_singleton,
    mul_div_mul_left _ _ hℓ.ne', ← mul_div_mul_left _ ((S.lam i : ℝ) ^ 2) hu.ne']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← log_prime_factors_sum_eq_log h, Finset.sum_mul]
  exact Finset.sum_le_sum fun ℓ hℓ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (supremum_bound ℓ hℓ) 2) (Real.log_natCast_nonneg _)

theorem prime_factor_selection_filter {u : ℕ → ℕ} (h : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ support_function_set (u i)) : (place_type_measure_minkowski_constructions.fin fun i => (ℓ i : ℕ)).valid_encoding_structure_conditional_midpoint_protocol R := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := h
  refine ⟨.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun _ e => by cases e⟩
  filter_upwards [hC, hℓ] with i hi mem
  refine le_trans ?_ hi
  simp only [place_type_measure_minkowski_constructions.u, card_le_pow_self, Int.cast_natCast, Nat.abs_cast, Nat.cast_le]
  exact Nat.le_of_mem_primeFactors (prime_in_set_iff_prime_factor.1 mem)

theorem exists_prime_factor_dominating_distance_witness_weighted_valuation_2 {u : ℕ → ℕ} (h : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.var_selector (.fin u)).ν x) ((S.var_selector (.fin u)).ν z) ≤
        dist ((S.var_selector (.fin P)).ν x) ((S.var_selector (.fin P)).ν z) := by
  have pick : ∀ i, ∃ h_prime : Nat.Primes, 2 ≤ u i → h_prime ∈ support_function_set (u i) ∧ ∀ ℓ ∈ support_function_set (u i),
      dist ((S.A.pl ℓ).scale_selection (S.rep x i)) ((S.A.pl ℓ).scale_selection (S.rep z i)) ≤
        dist ((S.A.pl h_prime).scale_selection (S.rep x i)) ((S.A.pl h_prime).scale_selection (S.rep z i)) := fun i => by
    by_cases h2 : 2 ≤ u i
    · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 h2
      obtain ⟨h_prime, h₀⟩ := (support_function_set (u i)).exists_max_image
        (fun ℓ => dist ((S.A.pl ℓ).scale_selection (S.rep x i)) ((S.A.pl ℓ).scale_selection (S.rep z i)))
        ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, prime_in_set_iff_prime_factor.2 hp⟩
      exact ⟨h_prime, fun _ => h₀⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h => absurd h h2⟩
  choose ℓ hℓ using pick
  have mem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ support_function_set (u i) := h.1.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, mem.mono fun i hi => prime_in_set_iff_prime_factor.1 hi, ?_⟩
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 (le_of_tendsto_of_tendsto
    (S.tendsto_dist_squared h (S.rep_satisfies_homogeneous_polynomial_eval x) (S.rep_satisfies_homogeneous_polynomial_eval z))
    (S.tendsto_dist_squared (prime_factor_selection_filter h mem) (S.rep_satisfies_homogeneous_polynomial_eval x) (S.rep_satisfies_homogeneous_polynomial_eval z)) ?_)
  exact h.1.mono fun i hi => S.max_prime_bound (sq i) hi rfl (hℓ i hi).2

end ramification_data_hahn_series_order_ramification
end entropy_decomposition_determinant.measure_minkowski_constructions
