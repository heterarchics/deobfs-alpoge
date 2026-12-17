import Proofs.minkowski_approximation

open scoped NNReal
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.approximation_sandwich_bounds
open bounded_height_framework.E.diophantine_sieve_construction (inv_sq nat_ceil_pow sieve_data_structure_growth_sequence_moments)
open entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments (sequence_finset)

theorem existence_of_sieve_sequences {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}
    {η : ℝ} {Λ : Finset ℝ} {𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ} (h : main_approximation_property_algebraic_number_theory_minkowski_2 𝒥) (hη : 0 ≤ η)
    (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, probabilistic_independence_bounds.holds_for_small_eta η l ⊆ module_map_teichmuller.support_interval p)
    (card : Λ.card * probabilistic_independence_bounds.log_ratio_expr η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, probabilistic_independence_bounds.hi_expand η l ≤ lam) :
    ∃ (ζ' : greedy_basis_inductive W n) (ξ : encoding_function_type W n),
      approx_congruence_structure_approximation_sandwich_bounds_3 η Λ lam ζ' (scaled_indicator 𝒥) ∧ full_conditions_bundle ζ' ξ (energy_sum η Λ) lam := by
  obtain ⟨ζ', ξ, property_row_ops_weighted_comb, cont, Z_satisfies_relation⟩ := h ne sub lam hl
  refine ⟨ζ', ξ, ⟨property_row_ops_weighted_comb, cont.exact, fun E a hE =>
    le_of_sq_le_sq ((Z_satisfies_relation E a hE).trans ?_) (by positivity)⟩, cont⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

private theorem full_conditions_bundle.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}
    {κ : ℝ} {lam : ℝ≥0} {ζ ζ' : greedy_basis_inductive W n} {ξ index_map_2 : encoding_function_type W n} (h : full_conditions_bundle ζ ξ κ lam)
    (hζ : @ζ' = @ζ) (hξ : @index_map_2 = @ξ) : full_conditions_bundle ζ' index_map_2 κ lam := by
  subst hζ hξ
  exact h

theorem main_sieve_construction_algebraic_number_theory_minkowski {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {J t : ℝ} {b C : ℕ} {θ : ℝ}
    (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t) (small : 3 * inv_sq t < 1 - θ)
    (range : t ^ b ≤ J) (left_kernel_of_one_minus_eps : 2 ≤ J)
    (derivation_orbit_set : bounded_height_framework.schanuel_constants_2.house_bound_automorphism d (fun p _ _ _ 𝒥 => main_approximation_property_algebraic_number_theory_minkowski_2 (p := p) 𝒥) n 10 2 b C J t) :
    ∃ (ζ ζ' : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n)
      (ξ : ∀ P : Nat.Primes, encoding_function_type (p := P) (A.res P) n),
      sieve_data_structure_growth_sequence_moments d b C J t (sequence_finset θ (inv_sq t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        approx_congruence_structure_approximation_sandwich_bounds_3 (inv_sq t) (sequence_finset θ (inv_sq t) (t ^ b)) (nat_ceil_pow b t) (ζ' P) (ζ P) ∧
        full_conditions_bundle (ζ' P) (ξ P) (energy_sum (inv_sq t) (sequence_finset θ (inv_sq t) (t ^ b))) (nat_ceil_pow b t) := by
  set Λ := sequence_finset θ (inv_sq t) (t ^ b)
  obtain ⟨hη, eta_bound⟩ := bounded_height_framework.E.diophantine_sieve_construction.inv_sq_bounds ht
  have hL : 0 < t ^ b := by positivity
  have hmem := growth_sequence_moments.elements_of_set_bounded h0 h1 hη eta_bound hL
  have hpos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (hmem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := derivation_orbit_set Λ
    (fun l hl => ⟨(hmem l hl).1,
      le_trans (le_mul_of_one_le_right (hpos l hl).le (by linarith)) (hmem l hl).2⟩)
    (growth_sequence_moments.consecutive_elements_gap h0 hη eta_bound hL)
  have diag_conjugator_low_eigenvalue : 27 ≤ t ^ b :=
    le_trans (by norm_num)
      ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
  have h_pow_bound_14 : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  let step_function_threshold_probabilistic_independence_bounds (P : Nat.Primes) : Prop := J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
  choose ζ' ξ cont_proof hcont using fun (P : Nat.Primes) (h : step_function_threshold_probabilistic_independence_bounds P) =>
    existence_of_sieve_sequences (hKN P h.1 h.2).2 hη.le (nonempty_approximation_sandwich_bounds h0 h1 hη eta_bound hL small)
      (subset_approximation_sandwich_bounds h0 h1 hη eta_bound diag_conjugator_low_eigenvalue (h_pow_bound_14.trans h.1)) (cardinality_times_matrix_bound_le_two h0 h1 hη eta_bound)
      (lam := nat_ceil_pow b t) fun l hl => (hmem l hl).2.trans bounded_height_framework.E.diophantine_sieve_construction.le_nat_ceil_pow
  refine ⟨fun P => if h : step_function_threshold_probabilistic_independence_bounds P then scaled_indicator (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : step_function_threshold_probabilistic_independence_bounds P then ζ' P h else fun _ _ => 0,
    fun P => if h : step_function_threshold_probabilistic_independence_bounds P then ξ P h else fun _ _ _ => 0,
    ⟨ht, fun l hl => ⟨hpos l hl, (hmem l hl).2⟩,
      (growth_sequence_moments.cardinality_bound_two_over_eta h0 h1 hη eta_bound).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ⟨?_, ?_⟩⟩
  · rw [inv_sq, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (cont_proof P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  · refine (hcont P ⟨h, h'⟩).congr ?_ ?_
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · funext A σ _ _
      exact dite_eq_left ⟨h, h'⟩

end bounded_height_framework.algebraic_number_theory_minkowski
