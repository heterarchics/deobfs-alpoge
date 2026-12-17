module
public import Proofs.approximation_map_existence_3
public import Proofs.convex_sum_pairing_bounds
public import Proofs.cone_divergence_independence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.density_ratio_evaluation_linearity
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

theorem ratio_bound_eight {G e d cl B₁ B₂ Λ : ℝ} (hG : 100 ≤ G) (he0 : 0 < e) (he1 : e ≤ 1 / 100) (moller_character_formula : 0 ≤ d)
    (hd : d ≤ G) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : cl ≤ G) (hB₁ : B₁ ≤ 100 * G ^ 5 / e) (hB₂ : B₂ ≤ 100 * G ^ 5 / e)
    (hΛ : (G / e) ^ 20 ≤ Λ) :
    d * (B₁ + B₂ + cl * (6 * G) * (2 * (6 * G) / e)) / (e ^ 2 / (8 * (6 * G)) * Λ) ≤ 1 / 10 := by
  set M := G / e with matrix_def_proof
  have hM : 10 ^ 4 ≤ M := by rw [matrix_def_proof, le_div_iff₀ he0]; nlinarith
  have h_comap_aeval : G = M * e := by rw [matrix_def_proof, div_mul_cancel₀ _ he0.ne']
  have omega1_relation : 0 ≤ M := by linarith
  have h_w_coord_bound : (10 : ℝ) ^ 8 ≤ M ^ 13 :=
    le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ M) (by norm_num : 2 ≤ 13))
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_min_spec : 0 < G := by linarith
  have g_pow_le_g_pow : G ^ 3 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hnum : B₁ + B₂ + cl * (6 * G) * (2 * (6 * G) / e) ≤ 272 * G ^ 5 / e := by
    have h1 : cl * (6 * G) * (2 * (6 * G) / e) ≤ G * (6 * G) * (2 * (6 * G) / e) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (by positivity)) (by positivity)
    have h2 : G * (6 * G) * (2 * (6 * G) / e) = 72 * (G ^ 3 / e) := by ring
    have h3 : G ^ 3 / e ≤ G ^ 5 / e := div_le_div_of_nonneg_right g_pow_le_g_pow he0.le
    have h4 : 100 * G ^ 5 / e = 100 * (G ^ 5 / e) := by ring
    have h5 : 272 * G ^ 5 / e = 272 * (G ^ 5 / e) := by ring
    rw [h4] at hB₁ hB₂
    rw [h5]
    linarith
  have hdn : d * (B₁ + B₂ + cl * (6 * G) * (2 * (6 * G) / e)) ≤ 272 * G ^ 6 / e := by
    have h1 := mul_le_mul_of_nonneg_left hnum moller_character_formula
    have h2 : d * (272 * G ^ 5 / e) ≤ G * (272 * G ^ 5 / e) := mul_le_mul_of_nonneg_right hd (by positivity)
    have h3 : G * (272 * G ^ 5 / e) = 272 * G ^ 6 / e := by ring
    linarith
  have key : 130560 * G ^ 7 ≤ e ^ 3 * Λ := by
    have h1 : 130560 * G ^ 7 = (M ^ 7 * e ^ 3) * (130560 * e ^ 4) := by rw [h_comap_aeval]; ring
    have h_component_weight_3 : e ^ 4 ≤ 1 := pow_le_one₀ he0.le (by linarith)
    have h2 : (M ^ 7 * e ^ 3) * (130560 * e ^ 4) ≤ (M ^ 7 * e ^ 3) * M ^ 13 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3 : (M ^ 7 * e ^ 3) * M ^ 13 = e ^ 3 * M ^ 20 := by ring
    have h4 : e ^ 3 * M ^ 20 ≤ e ^ 3 * Λ := mul_le_mul_of_nonneg_left hΛ (by positivity)
    linarith
  have hpos : 0 < e ^ 2 / (8 * (6 * G)) * Λ := by positivity
  rw [div_le_iff₀ hpos]
  have hr : 272 * G ^ 6 / e ≤ 1 / 10 * (e ^ 2 / (8 * (6 * G)) * Λ) := by
    have hL : 272 * G ^ 6 / e = 130560 * G ^ 7 / (480 * G * e) := by
      first | (field_simp; ring) | field_simp
    have hR : 1 / 10 * (e ^ 2 / (8 * (6 * G)) * Λ) = e ^ 3 * Λ / (480 * G * e) := by
      first | (field_simp; ring) | field_simp
    rw [hL, hR]
    exact div_le_div_of_nonneg_right key (by positivity)
  linarith

theorem evaluation_linearity_in_scaling (w₀ : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (κ : ℝ≥0)
    {E : product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) : w₀.parallel_set P n (κ • a) E = κ • w₀.parallel_set P n a E := by
  unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set
  split_ifs with h7
  · rw [additive_combinatorics_sieve.Cone.cone_construction_smul (w₀.sys P h7) ha κ hE, Core.nnonneg_smul]
  · exact (normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3 κ).symm

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem product_evaluation_linearity (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) {n : ℕ} {a : spectral_character_approximation.bounded_measurable_function L}
    (ha : ∀ τ, decreasing_truncated_sequence_prop n (a τ)) (κ : ℝ≥0) (E : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n))
    (hE : uniform_random_variable fun o i => E i o) :
    (span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P n ((κ • a) p.2) (E p)) =
      κ • span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P n (a p.2) (E p) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  rw [additive_combinatorics_sieve.scalar_mul_sum_commutes]
  refine congrArg _ (funext fun p => ?_)
  exact evaluation_linearity_in_scaling w.omega_is_good P (ha p.2) κ (independent_projection_additive_combinatorics_sieve (q := fun _ => (P : ℕ) ^ n) hE p)

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.density_ratio_evaluation_linearity
