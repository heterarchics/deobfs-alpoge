module
public import Proofs.energy_gap_measure_concentration
public import Proofs.log_power_asymptotics
public import Proofs.geometric_growth_sequence
import Proofs.embedding_height_bounds

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.approximation_sandwich_bounds
open measure_minkowski_constructions measure_minkowski_constructions.growth_sequence_moments probabilistic_independence_bounds

section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (eta_bound : η < 1 / 4)
include hη eta_bound

theorem le_good_regime_parameter_bounds : log_ratio_expr η ≤ η := by
  linarith [Real.add_one_le_exp (log_ratio_expr η), row_ops_weighted_comb.exp_upper_bound hη eta_bound]

theorem lo_times_bound (hx : 0 < x) : lo η x * log_ratio_expr η ≤ hi_expand η x - lo η x := by
  have ratio : hi_expand η x = lo η x * Real.exp (log_ratio_expr η) := by
    rw [log_ratio_expr, Real.exp_log (div_pos (by linarith) (by linarith)), lo, hi_expand, mul_assoc,
      mul_div_cancel₀ _ (by linarith)]
  rw [ratio]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (log_ratio_expr η)) (row_ops_weighted_comb.lo_pos_and_le_upper eta_bound hx).le]

theorem upper_bound_epsilon_bound_formulas_2 (hx : 0 < x) : hi_expand η x ≤ (1 + η) * lo η x := by
  rw [hi_expand, lo]
  nlinarith [mul_pos (mul_pos hx hη) (by linarith : (0 : ℝ) < 1 - η)]

private theorem squared_lo_bounds (hx : 0 < x) : lo η x ^ 2 * log_ratio_expr η ≤ (hi_expand η x ^ 2 - lo η x ^ 2) / 2 ∧
    (hi_expand η x ^ 2 - lo η x ^ 2) / 2 ≤ (1 + η) ^ 2 * (lo η x ^ 2 * log_ratio_expr η) := by
  have a₀ := row_ops_weighted_comb.lo_pos_and_le_upper eta_bound hx
  have h₁ := lo_times_bound hη eta_bound hx
  have h₂ := row_ops_weighted_comb.minus_lo_bound hη eta_bound hx
  have h₃ := upper_bound_epsilon_bound_formulas_2 hη eta_bound hx
  have s₀ := row_ops_weighted_comb.lo_upper_bound_by_embedding hη hx
  have w₀ := row_ops_weighted_comb.nonneg_on_zero_three hη eta_bound
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h₁ a₀.le, sq_nonneg (hi_expand η x - lo η x)]
  · nlinarith [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ hi_expand η x + lo η x),
      mul_le_mul_of_nonneg_left (show hi_expand η x + lo η x ≤ 2 * ((1 + η) * lo η x) by nlinarith)
        (by positivity : (0 : ℝ) ≤ (1 + η) * lo η x * log_ratio_expr η)]

theorem sum_lo_sandwich_approximation_sandwich_bounds_3 (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * log_ratio_expr η ≤ gap_sum η Λ ∧
      gap_sum η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * log_ratio_expr η := by
  rw [gap_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => lo_times_bound hη eta_bound (hΛ l hl), Finset.sum_le_sum fun l hl =>
    (row_ops_weighted_comb.minus_lo_bound hη eta_bound (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩

theorem sum_squared_lo_sandwich (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l ^ 2 * log_ratio_expr η ≤ energy_sum η Λ ∧
      energy_sum η Λ ≤ (1 + η) ^ 2 * ∑ l ∈ Λ, lo η l ^ 2 * log_ratio_expr η := by
  rw [energy_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => (squared_lo_bounds hη eta_bound (hΛ l hl)).1,
    Finset.sum_le_sum fun l hl => (squared_lo_bounds hη eta_bound (hΛ l hl)).2⟩

end Windows

theorem tendsto_squeeze_with_factor {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ))
    (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + inv_sq J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have up : Tendsto (fun J => (1 + inv_sq J) ^ m * (f J / l J)) atTop (𝓝 κ) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ)).add growth_sequence_moments.intertwining_eta_tendsto_zero).pow m).mul lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim up ?_ ?_
  · exact h.mono fun J left_kernel_of_one_minus_eps => div_le_div_of_nonneg_right left_kernel_of_one_minus_eps.1 (hl J)
  · exact h.mono fun J left_kernel_of_one_minus_eps => (div_le_div_of_nonneg_right left_kernel_of_one_minus_eps.2 (hl J)).trans_eq (mul_div_assoc _ _ _)

section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (eta_bound : η < 1 / 4)
include h0 h1 hη eta_bound

theorem nonempty_approximation_sandwich_bounds (hL : 0 < L) (small : 3 * η < 1 - θ) : (sequence_finset θ η L).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro e
  have s := first_moment_approximation_bound h0 h1 hη eta_bound hL
  rw [e, Finset.sum_empty, zero_sub, abs_neg, abs_of_pos (mul_pos (by linarith) hL)] at s
  nlinarith

theorem subset_approximation_sandwich_bounds (hL : 27 ≤ L) {p : ℕ} (hp : 2 * L ≤ p) :
    ∀ l ∈ sequence_finset θ η L, holds_for_small_eta η l ⊆ support_interval p := by
  intro l hl μ hμ
  obtain ⟨low, high⟩ := elements_of_set_bounded h0 h1 hη eta_bound (by linarith) l hl
  have two : 2 < lo η l := by rw [lo]; nlinarith
  exact ⟨two.trans hμ.1, by linarith [hμ.2]⟩

theorem cardinality_times_matrix_bound_le_two : (sequence_finset θ η L).card * log_ratio_expr η ≤ 2 := by
  exact (mul_le_mul (cardinality_bound_two_over_eta h0 h1 hη eta_bound) (le_good_regime_parameter_bounds hη eta_bound) (row_ops_weighted_comb.nonneg_on_zero_three hη eta_bound)
    (by positivity)).trans_eq (div_mul_cancel₀ 2 hη.ne')

end Side

structure approx_congruence_structure_approximation_sandwich_bounds_3 {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} (η : ℝ) (Λ : Finset ℝ)
    (lam : ℝ≥0) (ζ' ζ : greedy_basis_inductive W n) : Prop where
  property_row_ops_weighted_comb : minkowski_functional_axioms ζ' (energy_sum η Λ) (gap_sum η Λ) lam
  exact : global_zeta_properties ζ' (energy_sum η Λ)
  Z_satisfies_relation : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → saturation_set → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    proper_analytic_action_data (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ √(2 * n) * η * (∑ q, (a q : ℝ)) * lam

theorem approx_congruence_structure_approximation_sandwich_bounds_3.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {η : ℝ}
    {Λ : Finset ℝ} {lam : ℝ≥0} {ζ' ζ index_map_2 ξ : greedy_basis_inductive W n} (h : approx_congruence_structure_approximation_sandwich_bounds_3 η Λ lam ζ' ζ) (e' : @index_map_2 = @ζ')
    (e : @ξ = @ζ) : approx_congruence_structure_approximation_sandwich_bounds_3 η Λ lam index_map_2 ξ := by
  subst e' e
  exact h

theorem exists_approx_congruence_approximation_sandwich_bounds_3 {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {η : ℝ}
    {Λ : Finset ℝ} {𝒥 : combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ} (h : good_combinatorial_property 𝒥) (hη : 0 ≤ η) (ne : Λ.Nonempty)
    (sub : ∀ l ∈ Λ, holds_for_small_eta η l ⊆ support_interval p) (card : Λ.card * log_ratio_expr η ≤ 2) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, hi_expand η l ≤ lam) : ∃ ζ', approx_congruence_structure_approximation_sandwich_bounds_3 η Λ lam ζ' (scaled_indicator 𝒥) := by
  obtain ⟨ζ, zeta, exact, Z_satisfies_relation⟩ := h ne sub lam hl
  refine ⟨ζ, zeta, exact, fun E a hE => ?_⟩
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ _ := Z_satisfies_relation E a hE
    _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by ring

theorem main_asymptotic_existence_approximation_sandwich_bounds_3 {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A}
    (hB : main_automorphic_form_construction d fun p _ _ _ 𝒥 => good_combinatorial_property (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) :
    ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n),
      3 ≤ b ∧
      (∀ᶠ J in atTop, sieve_data_structure_growth_sequence_moments d b C J (Λ J) (ζ J) ∧
        ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
          approx_congruence_structure_approximation_sandwich_bounds_3 (inv_sq J) (Λ J) (nat_ceil_pow b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => entropy_bound_function J (Λ J) / (nat_ceil_pow b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => sum_lo_times J (Λ J) / nat_ceil_pow b J) atTop (𝓝 (1 - θ)) := by
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨b, h_growth_bound_12, h_place_height⟩ : ∃ b, 3 ≤ b ∧ b₀ ≤ b := ⟨max b₀ 3, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨C, hC⟩ := hb₀ b h_place_height
  have hb : b ≠ 0 := by omega
  have cubic_growth_bound := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have below : ∀ᶠ J : ℝ in atTop, 2 * Real.log J ^ b ≤ J ^ 10 := by
    filter_upwards [log_pow_le_rpow_eventually_growth_sequence_moments_3 b one_pos, eventually_ge_atTop (2 : ℝ)] with J h left_kernel_of_one_minus_eps
    rw [Real.rpow_one] at h
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ J) (show 2 ≤ 10 by norm_num)]
  let K (P : Nat.Primes) := greedy_basis_inductive (p := P) (A.res P) n
  have : ∀ P, Nonempty (K P) := fun P => by
    dsimp only [K, greedy_basis_inductive]; exact ⟨fun _ _ => Classical.ofNonempty⟩
  let Λ J := sequence_finset θ (inv_sq J) (Real.log J ^ b)
  have step : ∀ᶠ J : ℝ in atTop, ∃ z : (∀ P, K P) × (∀ P, K P), sieve_data_structure_growth_sequence_moments d b C J (Λ J) z.1 ∧
        ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
          approx_congruence_structure_approximation_sandwich_bounds_3 (inv_sq J) (Λ J) (nat_ceil_pow b J) (z.2 P) (z.1 P) := by
    filter_upwards [hC, cubic_growth_bound, (growth_sequence_moments.intertwining_eta_tendsto_zero.const_mul 3).eventually_lt_const
      (by linarith : (3 : ℝ) * 0 < 1 - θ), (log_pow_tendsto_atTop hb).eventually_ge_atTop 27, below]
      with J left_kernel_of_one_minus_eps h3 hs h_exp_lower_bound_4 hp
    obtain ⟨eta_pos, eta_lt_quarter⟩ := inv_sq_bounds h3
    have hL : 0 < Real.log J ^ b := pow_pos (by linarith) b
    have mem := elements_of_set_bounded h0 h1 eta_pos eta_lt_quarter hL
    obtain ⟨𝒥, hK, lifts⟩ := left_kernel_of_one_minus_eps (Λ J)
      (fun l hl => ⟨(mem l hl).1, le_trans (by rw [hi_expand]; nlinarith [(mem l hl).1]) (mem l hl).2⟩)
      (consecutive_elements_gap h0 eta_pos eta_lt_quarter hL)
    have pick : ∀ P : Nat.Primes, ∃ z : K P × K P,
        ∀ h h', @z.1 = @scaled_indicator _ _ _ _ _ _ _ (𝒥 P h h') ∧ approx_congruence_structure_approximation_sandwich_bounds_3 (inv_sq J) (Λ J) (nat_ceil_pow b J) z.2 z.1 :=
      fun P => by
        by_cases h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
        · obtain ⟨z, hz⟩ := exists_approx_congruence_approximation_sandwich_bounds_3 (hK P h.1 h.2).2 eta_pos.le
            (nonempty_approximation_sandwich_bounds h0 h1 eta_pos eta_lt_quarter hL hs)
            (subset_approximation_sandwich_bounds h0 h1 eta_pos eta_lt_quarter h_exp_lower_bound_4 (by linarith [h.1])) (cardinality_times_matrix_bound_le_two h0 h1 eta_pos eta_lt_quarter)
            (lam := nat_ceil_pow b J) fun l hl => by
              rw [NNReal.coe_natCast]; exact (mem l hl).2.trans le_nat_ceil_pow
          exact ⟨(@scaled_indicator _ _ _ _ _ _ _ (𝒥 P h.1 h.2), z), fun _ _ => ⟨rfl, hz⟩⟩
        · exact ⟨Classical.ofNonempty, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
    choose z hz using pick
    refine ⟨(fun P => (z P).1, fun P => (z P).2), ⟨h3, fun l hl => ⟨by linarith [(mem l hl).1],
      (mem l hl).2⟩, (cardinality_bound_two_over_eta h0 h1 eta_pos eta_lt_quarter).trans_eq ?_, 𝒥, fun P h h' => ⟨(hK P h h').1,
      (hz P h h').1⟩, lifts⟩, fun P h h' => (hz P h h').2⟩
    rw [growth_sequence_moments.inv_sq, inv_pow, div_inv_eq_mul]
  obtain ⟨z, hz⟩ := Filter.skolem.1 step
  refine ⟨b, C, Λ, fun J => (z J).1, fun J => (z J).2, h_growth_bound_12, hz, ?_, ?_⟩
  · exact asymptotic_ratio_converges hb 2 (f := fun J => entropy_bound_function J (Λ J))
      (cubic_growth_bound.mono fun J ht => second_moment_approximation_bound h0 h1 (inv_sq_bounds ht).1 (inv_sq_bounds ht).2
        (pow_pos (by linarith) b))
  · simpa only [pow_one] using asymptotic_ratio_converges hb 1 (f := fun J => sum_lo_times J (Λ J))
      (cubic_growth_bound.mono fun J ht => by
        simpa only [pow_one] using first_moment_approximation_bound h0 h1 (inv_sq_bounds ht).1 (inv_sq_bounds ht).2
          (pow_pos (by linarith) b))

end entropy_decomposition_determinant.module_map_teichmuller.approximation_sandwich_bounds
