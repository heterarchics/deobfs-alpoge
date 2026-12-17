module
public import Proofs.shifted_submodule_measure
public import Proofs.log_power_growth_bounds
public import Proofs.growth_sequence_moments
import Proofs.weighted_interval_bounds

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.approximation_sandwich_bounds
open measure_minkowski_constructions measure_minkowski_constructions.growth_sequence_moments probabilistic_independence_bounds

section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (eta_bound : η < 1 / 4)
include hη eta_bound

theorem le_eta : eval_option_pl_u η ≤ η := by linarith [Real.add_one_le_exp (eval_option_pl_u η), row_ops_weighted_comb.exp_le_one_plus_eta hη eta_bound]

theorem lo_times_le_minus_lo (hx : 0 < x) : lo η x * eval_option_pl_u η ≤ hi_embedding η x - lo η x := by
  have pos : 0 < 1 - η / 4 := by linarith
  have log := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + η / 2) pos)
  refine (mul_le_mul_of_nonneg_left log (row_ops_weighted_comb.lo_positive_row_ops_weighted_comb eta_bound hx).le).trans_eq ?_
  rw [lo, hi_embedding, mul_sub, mul_assoc, mul_div_cancel₀ _ pos.ne', mul_one]

theorem le_one_plus_eta_times_lo (hx : 0 < x) : hi_embedding η x ≤ (1 + η) * lo η x := by
  rw [lo, hi_embedding, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hx.le

theorem sum_lo_sandwich_approximation_sandwich_bounds_2 (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * eval_option_pl_u η ≤ gap_sum η Λ ∧ gap_sum η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * eval_option_pl_u η := by
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => lo_times_le_minus_lo hη eta_bound (hΛ l hl),
    Finset.sum_le_sum fun l hl => (row_ops_weighted_comb.gap_bounded_by_product hη eta_bound (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩

theorem sum_lo_squared_sandwich (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l ^ 2 * eval_option_pl_u η ≤ energy_sum η Λ ∧ energy_sum η Λ ≤ (1 + η) ^ 2 * ∑ l ∈ Λ, lo η l ^ 2 * eval_option_pl_u η := by
  rw [Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun l hl => ?_, Finset.sum_le_sum fun l hl => ?_⟩
  all_goals
    have pos := row_ops_weighted_comb.lo_positive_row_ops_weighted_comb eta_bound (hΛ l hl)
    have le := row_ops_weighted_comb.lo_le_upper_bound hη (hΛ l hl)
    rw [show (hi_embedding η l ^ 2 - lo η l ^ 2) / 2 = (hi_embedding η l + lo η l) / 2 * (hi_embedding η l - lo η l) by ring]
  · rw [sq, mul_assoc]
    exact mul_le_mul (by linarith) (lo_times_le_minus_lo hη eta_bound (hΛ l hl)) (mul_nonneg pos.le (row_ops_weighted_comb.sqrt_two_pow_j_inv_nonneg hη eta_bound))
      (by linarith)
  · refine (mul_le_mul (show _ ≤ (1 + η) * lo η l by linarith [le_one_plus_eta_times_lo hη eta_bound (hΛ l hl)])
      (row_ops_weighted_comb.gap_bounded_by_product hη eta_bound (hΛ l hl)) (by linarith) (by positivity)).trans_eq (by ring)
end Windows

theorem squeeze_tendsto_ratio {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ)) (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + inverse_log_squared J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have above := ((valuation_ring_derivation_tendsto_zero.const_add 1).pow m).mul lim
  rw [add_zero, one_pow, one_mul] at above
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim above (h.mono fun J left_kernel_of_one_minus_eps => ?_) (h.mono fun J left_kernel_of_one_minus_eps => ?_)
  · exact div_le_div_of_nonneg_right left_kernel_of_one_minus_eps.1 (hl J)
  · exact (div_le_div_of_nonneg_right left_kernel_of_one_minus_eps.2 (hl J)).trans_eq (mul_div_assoc _ _ _)

section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (eta_bound : η < 1 / 4)
include h0 h1 hη eta_bound

theorem theta_eta_set_nonempty (hL : 0 < L) (small : 3 * η < 1 - θ) : (sequence_finset θ η L).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro empty
  have sum := first_moment_approximation h0 h1 hη eta_bound hL
  rw [empty, Finset.sum_empty, zero_sub, abs_neg] at sum
  exact absurd ((le_abs_self _).trans sum) (not_le.2 (mul_lt_mul_of_pos_right small hL))

theorem theta_eta_set_subset (hL : 27 ≤ L) {p : ℕ} (hp : 2 * L ≤ p) : ∀ l ∈ sequence_finset θ η L, shift_join η l ⊆ support_interval p := by
  intro l hl
  obtain ⟨low, high⟩ := finset_element_bounds h0 h1 hη eta_bound (by linarith) l hl
  refine Set.Ioo_subset_Ioo ?_ (by linarith)
  rw [lo]
  nlinarith

theorem theta_eta_set_card_bound : (sequence_finset θ η L).card * eval_option_pl_u η ≤ 2 :=
  (mul_le_mul (set_cardinality_bound h0 h1 hη eta_bound) (le_eta hη eta_bound) (row_ops_weighted_comb.sqrt_two_pow_j_inv_nonneg hη eta_bound) (by positivity)).trans_eq
    (div_mul_cancel₀ _ hη.ne')
end Side

structure approx_congruence_structure_approximation_sandwich_bounds_2 {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} (η : ℝ) (Λ : Finset ℝ) (lam : ℝ≥0)
    (ζ' ζ : greedy_basis_inductive W n) : Prop where
  weighted_sum_is_homomorphism : minkowski_functional_axioms ζ' (energy_sum η Λ) (gap_sum η Λ) lam
  exact : global_zeta_properties ζ' (energy_sum η Λ)
  of_target : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    uniform_random_variable (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ √(2 * n) * η * (∑ q, (a q : ℝ)) * lam

theorem approx_congruence_structure_approximation_sandwich_bounds_2.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {lam : ℝ≥0}
    {ζ' ζ index_map_x ξ : greedy_basis_inductive W n} (h : approx_congruence_structure_approximation_sandwich_bounds_2 η Λ lam ζ' ζ) (e' : @index_map_x = @ζ') (e : @ξ = @ζ) : approx_congruence_structure_approximation_sandwich_bounds_2 η Λ lam index_map_x ξ := by
  subst e' e
  exact h

theorem exists_approx_congruence_approximation_sandwich_bounds_2 {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
    {𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ} (h : approximation_bound_property_module_map_teichmuller 𝒥) (hη : 0 ≤ η) (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, shift_join η l ⊆ support_interval p)
    (card : Λ.card * eval_option_pl_u η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, hi_embedding η l ≤ lam) : ∃ ζ', approx_congruence_structure_approximation_sandwich_bounds_2 η Λ lam ζ' (pairing_map 𝒥) := by
  obtain ⟨ζ', weighted_sum_is_homomorphism, exact, of_target⟩ := h ne sub lam hl
  refine ⟨ζ', weighted_sum_is_homomorphism, exact, fun E a hE => le_of_sq_le_sq ((of_target E a hE).trans ?_) (by positivity)⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

theorem main_asymptotic_existence_approximation_sandwich_bounds_2 {A : adelic_structure} {d : entropy_structure A} (hB : main_automorphic_form_construction d fun p _ _ _ 𝒥 => approximation_bound_property_module_map_teichmuller (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) :
    ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n), 3 ≤ b ∧
      (∀ᶠ J in atTop, good_set_existence d b C J (Λ J) (ζ J) ∧ ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        approx_congruence_structure_approximation_sandwich_bounds_2 (inverse_log_squared J) (Λ J) (log_pow_ceil b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => node_ceil_bound J (Λ J) / (log_pow_ceil b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => sum_lo_times_log_ratio_endpoints J (Λ J) / log_pow_ceil b J) atTop (𝓝 (1 - θ)) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨C, hC⟩ := hb₀ (max b₀ 3) (le_max_left _ _)
  have hb : 3 ≤ max b₀ 3 := le_max_right _ _
  set b := max b₀ 3
  set Λ : ℝ → Finset ℝ := fun J => sequence_finset θ (inverse_log_squared J) (Real.log J ^ b)
  have cubic_growth_dominance := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have small : ∀ᶠ J in atTop, 3 * inverse_log_squared J < 1 - θ :=
    (valuation_ring_derivation_tendsto_zero.const_mul 3).eventually_lt_const (by linarith)
  have good_set_exists : ∀ᶠ J in atTop, ∃ ζ : (∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n, good_set_existence d b C J (Λ J) ζ.1 ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        approx_congruence_structure_approximation_sandwich_bounds_2 (inverse_log_squared J) (Λ J) (log_pow_ceil b J) (ζ.2 P) (ζ.1 P) := by
    filter_upwards [hC, cubic_growth_dominance, small, log_pow_le_rpow_eventually_growth_sequence_moments_2 b one_pos, eventually_ge_atTop 2]
      with J construct_jacket_instance ht small range left_kernel_of_one_minus_eps
    obtain ⟨hη, eta_bound⟩ := sieve_in_unit_interval ht
    have hL : 0 < Real.log J ^ b := by positivity
    have mem := finset_element_bounds h0 h1 hη eta_bound hL
    have pos : ∀ l ∈ Λ J, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
    obtain ⟨𝒥, hKN, lifts⟩ := construct_jacket_instance (Λ J) (fun l hl => ⟨(mem l hl).1,
      le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (set_elements_strictly_increasing h0 hη eta_bound hL)
    have low : 27 ≤ Real.log J ^ b :=
      le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
    have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
      rw [Real.rpow_one] at range
      nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
    choose ζ' coproduct_filter_object using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
      exists_approx_congruence_approximation_sandwich_bounds_2 (hKN P h.1 h.2).2 hη.le (theta_eta_set_nonempty h0 h1 hη eta_bound hL small)
        (theta_eta_set_subset h0 h1 hη eta_bound low (high.trans h.1)) (theta_eta_set_card_bound h0 h1 hη eta_bound) (lam := log_pow_ceil b J)
        fun l hl => (mem l hl).2.trans log_pow_le_log_pow_ceil
    refine ⟨(fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then pairing_map (𝒥 P h.1 h.2) else fun _ _ => 0,
      fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0),
      ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (set_cardinality_bound h0 h1 hη eta_bound).trans_eq ?_, 𝒥,
        fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
    · rw [inverse_log_squared, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · refine (coproduct_filter_object P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  have : ∀ _ : ℝ, Nonempty ((∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n) := fun _ => ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ _ => 0⟩
  obtain ⟨ζ, hζ⟩ := good_set_exists.choice
  refine ⟨b, C, Λ, fun J => (ζ J).1, fun J => (ζ J).2, hb, hζ,
    tendsto_ratio_log_power (by omega) 2 (cubic_growth_dominance.mono fun J ht => ?_), ?_⟩
  · exact second_moment_approximation h0 h1 (sieve_in_unit_interval ht).1 (sieve_in_unit_interval ht).2 (by positivity)
  · simpa only [pow_one] using tendsto_ratio_log_power (b := b) (by omega) 1 (f := fun J => sum_lo_times_log_ratio_endpoints J (Λ J))
      (cubic_growth_dominance.mono fun J ht => by
        simpa only [pow_one] using first_moment_approximation h0 h1 (sieve_in_unit_interval ht).1 (sieve_in_unit_interval ht).2 (by positivity))

end entropy_decomposition_determinant.module_map_teichmuller.approximation_sandwich_bounds
