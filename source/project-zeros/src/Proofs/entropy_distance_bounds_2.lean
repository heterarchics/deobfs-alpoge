module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.entropy_distance_bounds_3
public import Proofs.cone_cross_entropy_bound
public import Proofs.cone_decomposition_validity
public import Proofs.cone_divergence_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.entropy_distance_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

theorem entropy_bound_via_disagreement {Γ Δ : Type} [Fintype Γ] {D : product_finite_type → Γ} {β : product_finite_type → Δ} (hD : Loc D) (hβ : Loc β)
    (f : Δ → Γ) :
    H D ≤ H β + Real.binEntropy (probability_x fun o => D o ≠ f (β o)) +
      (probability_x fun o => D o ≠ f (β o)) * Real.log (Fintype.card Γ) := by
  have h1 := entropy_bound_via_hamming hD hβ f Finset.univ fun _ => Finset.mem_univ _
  have h2 : H D ≤ H (shifted_pair D β) := entropy_deterministic_map (hD.shifted_pair hβ) fun o o' h => congrArg Prod.fst h
  rw [Finset.card_univ] at h1
  linarith

theorem dist_bound_by_entropy_entropy_distance_bounds (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a)
    (imaginary_part_inequality : ∀ m μ, a m μ ≤ 1) {E E' : product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) (h_k_exists_2 : uniform_random_variable E') :
    dist (w.parallel_set P n a E) (w.parallel_set P n a E') ≤ 4 * √(H fun o => E o - E' o) := by
  unfold main_construction_data_additive_combinatorics_sieve.parallel_set
  split_ifs with h7
  · rw [(w.core P).core_map_is_isometry.dist_eq]
    have hm := additive_combinatorics_sieve.Cone.cone_lipschitz_bound (w.sys P h7) ha (ϱ := 1) (fun μ _ => imaginary_part_inequality 0 μ) hE h_k_exists_2
    simpa using hm
  · rw [dist_self]; positivity

theorem dist_product_eval_bound_by_entropy {σ : Type} [Fintype σ] [DecidableEq σ] (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    {n : ℕ} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, decreasing_truncated_sequence_prop n (a α)) (imaginary_part_inequality : ∀ α m μ, a α m μ ≤ 1)
    {E E' : σ → product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable fun o α => E α o) (h_k_exists_2 : uniform_random_variable fun o α => E' α o) :
    dist (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P n (a α) (E α))
        (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P n (a α) (E' α)) ≤
      4 * √(H fun o => (fun α => E α o) - fun α => E' α o) := by
  have g_lt_encard : ∀ F : σ → product_finite_type → ZMod ((P : ℕ) ^ n), (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P n (a α) (F α)) =
      (w.core P).core_morphism_map (additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P hP) n a fun o α => F α o) := fun F => by
    unfold additive_combinatorics_sieve.Cone.cone_module_from_family
    simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos hP]
    exact (entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction.flat_rep_sum_commutes _ _ _ _).symm
  rw [g_lt_encard E, g_lt_encard E', (w.core P).core_map_is_isometry.dist_eq]
  have hm := additive_combinatorics_sieve.Cone.cone_lipschitz_in_F (w.sys P hP) ha (ϱ := 1) (fun α μ _ => imaginary_part_inequality α 0 μ) hE h_k_exists_2
  simpa using hm

theorem entropy_of_pair_bound {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    {X X' : product_finite_type → ∀ α, ZMod (Q α)} (hX : Loc X) (hX' : Loc X') {τ S : ℝ} (g_nonzero_tau : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hpr : probability_x (fun o => X o ≠ X' o) ≤ τ) (hS : ∑ α, Real.log (Q α) ≤ S) :
    √(H fun o => if X o = X' o then none else some (X o, X' o)) ≤ 2 * sqrt_three_tau_power_plus_tau_h τ S := by
  classical
  have hβ : Loc fun o => if X o = X' o then none else some (X o, X' o) :=
    (hX.shifted_pair hX').comp fun x : (∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)) =>
      if x.1 = x.2 then none else some (x.1, x.2)
  have prime_dvd_pow : (probability_x fun o => (if X o = X' o then none else some (X o, X' o)) ≠ none) = probability_x fun o => X o ≠ X' o :=
    independent_family_measure.probability_congr fun o => by split_ifs with h <;> simp [h]
  have h_log_height_nonneg_2 : ∀ α, (Q α : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (Q α)
  have h_card_pos : ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) = ∏ α, (Q α : ℝ) := by
    simp only [Fintype.card_pi, ZMod.card, Nat.cast_prod]
  have height_log_bound : Real.log ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) = ∑ α, Real.log (Q α) := by
    rw [h_card_pos, Real.log_prod fun α _ => h_log_height_nonneg_2 α]
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _) hS
  have hc1 : (1 : ℝ) ≤ ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) := by exact_mod_cast Fintype.card_pos
  have log_card_bound_3 : Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))))) ≤ 1 + 2 * S := by
    rw [Fintype.card_option, Fintype.card_prod]
    push_cast
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← hc] at height_log_bound hc1 ⊢
    have hc0 : 0 < c := by linarith
    have h1 : Real.log (c * c + 1) ≤ Real.log (2 * (c * c)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (by norm_num) (mul_pos hc0 hc0).ne', Real.log_mul hc0.ne' hc0.ne', height_log_bound] at h1
    have h2 := Real.log_two_lt_d9
    linarith
  have hF := entropy_bound_by_cardinality hβ none
  rw [prime_dvd_pow] at hF
  have hp0 := independent_family_measure.nonneg_modular_update_probability fun o => X o ≠ X' o
  have hb := binomial_entropy_power_bound hp0 (independent_family_measure.probability_at_most_one _)
  have hr : (probability_x fun o => X o ≠ X' o) ^ ((3 : ℝ) / 4) ≤ τ ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow hp0 hpr (by norm_num)
  have l_pos : 0 ≤ Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))))) :=
    Real.log_natCast_nonneg _
  have hpL : (probability_x fun o => X o ≠ X' o) * Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)))))
      ≤ τ + 2 * (τ * S) :=
    calc _ ≤ τ * (1 + 2 * S) := mul_le_mul hpr log_card_bound_3 l_pos g_nonzero_tau
      _ = τ + 2 * (τ * S) := by ring
  have pow_bound_le_2 : τ ≤ τ ^ ((3 : ℝ) / 4) := by
    rcases g_nonzero_tau.eq_or_lt with h | h
    · rw [← h]; simp
    · have := Real.rpow_le_rpow_of_exponent_ge h hτ1 (by norm_num : (3 : ℝ) / 4 ≤ 1)
      rwa [Real.rpow_one] at this
  have transfer_prop_a : sqrt_three_tau_power_plus_tau_h τ S ^ 2 = 3 * τ ^ ((3 : ℝ) / 4) + τ * S := by
    unfold sqrt_three_tau_power_plus_tau_h; rw [Real.sq_sqrt (by positivity)]
  have h4 : (2 * sqrt_three_tau_power_plus_tau_h τ S) ^ 2 = 4 * sqrt_three_tau_power_plus_tau_h τ S ^ 2 := by ring
  have hle : H (fun o => if X o = X' o then none else some (X o, X' o)) ≤ (2 * sqrt_three_tau_power_plus_tau_h τ S) ^ 2 := by
    have im_lower_bound_relaxation : 0 ≤ τ ^ ((3 : ℝ) / 4) := Real.rpow_nonneg g_nonzero_tau _
    have h_tau_in_s : 0 ≤ τ * S := mul_nonneg g_nonzero_tau hS0
    rw [h4, transfer_prop_a]; linarith
  calc _ ≤ √((2 * sqrt_three_tau_power_plus_tau_h τ S) ^ 2) := Real.sqrt_le_sqrt hle
    _ = 2 * sqrt_three_tau_power_plus_tau_h τ S := Real.sqrt_sq (by unfold sqrt_three_tau_power_plus_tau_h; positivity)

end spectral_character_approximation.zmod_equidistribution_main.entropy_distance_bounds
