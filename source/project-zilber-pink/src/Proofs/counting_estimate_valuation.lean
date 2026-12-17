module
public import Proofs.gauss_sum_cone_definitions
public import Proofs.field_main_construction
public import Proofs.entropy_difference_bounds
public import Proofs.energy_decomposition_bound
import Proofs.cone_norm_identities

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D)
  {n : ℕ} {T poly_bounded_at : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

open Classical in
theorem main_counting_estimate_field_valuation_galois (hW : prime_interval_and_condition_prop) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ poly_bounded_at)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (infty_not_in_good_set : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (sieve_nonzero_cond : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ poly_bounded_at ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_scaling_factor : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E : I → saturation_set → ZMod (p ^ n)) (hE : proper_analytic_action_data fun ω α => E α ω) (s : Option ℤ) (hs : one_point_zmod_conversion p s ∉ N)
    {Θ : Type} [Fintype Θ] (Z : saturation_set → Θ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data Z) (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T))
    (A : Finset I) (h_compat : i ∉ A) (h_is_integral_5 : j ∉ A) (infinite_place_coefficient_data : Θ → ZMod (p ^ n)) (κ : I → Θ → ZMod (p ^ n))
    (hL : probability_x (fun ω => linear_combination_mod_pn E i j s ω ≠ infinite_place_coefficient_data (Z ω)) ≤ τ)
    (hA : ∀ α ∈ A, probability_x (fun ω => E α ω ≠ κ α (Z ω)) ≤ τ) (t : ℝ≥0) (ht : (t : ℝ) ≤ poly_bounded_at) :
    let x := cone_construction_additive_combinatorics_sieve S n b E i j
    ∀ r, p_adic_norm_formula (fibonacci_map_zmod_p p N (one_point_elim_weight x) r) ^ 2 + 2 * N.card * cone_bound_expression p n b i j A t -
        error_term_bound_additive_combinatorics_sieve poly_bounded_at T τ (Fintype.card I) N.card ≤
      p_adic_norm_formula (fibonacci_map_zmod_p p (insert (one_point_zmod_conversion p s) N) (Function.update (one_point_elim_weight x) (one_point_zmod_conversion p s) (t • gamma_condition W Z)) r) ^ 2 := by
  dsimp only
  intro r
  obtain ⟨E'', L, L', Δ, Z', hU, hF, h_ae_linear, h_good_sequence, h1, h2⟩ :=
    field_main_construction_theorem S b N hW hT hn hij hcard hb b_le_approximation hsupp hint infty_not_in_good_set hk sieve_nonzero_cond hτ h_scaling_factor E hE s hs Z one_point_weighted_sum_probabilistic_independence_bounds hΘ A
      h_compat h_is_integral_5 infinite_place_coefficient_data κ hL hA t ht
  have hint' : ∀ m, ∀ μ ∈ support_interval p, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ := fun m μ _ => hint m μ
  have hd : ∀ m, ∀ μ ∈ support_interval p, b i m μ = b j m μ ∨
      (2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b i m μ : ℝ) - b j m μ = 0
    · left
      exact NNReal.coe_injective (sub_eq_zero.mp h0)
    · right
      exact ⟨(sieve_nonzero_cond m μ h0).2.1, (sieve_nonzero_cond m μ h0).2.2⟩
  have hex := energy_bound_with_update S i j b N hW hij hb hint' hd infty_not_in_good_set hk E'' hU hs hF h_ae_linear A h_compat h_is_integral_5 h_good_sequence t r
  have hnum := main_entropy_bound_with_error hW hT hn (hb i) (hb j) (fun m μ => b_le_approximation i m μ) (hsupp i) hint N hk sieve_nonzero_cond t ht
  simp only [cone_defect_entropy_bounds.cone_norm_invariance] at hex ⊢
  have hφ : 0 ≤ mutual_info_fano_fintype (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2) := by
    unfold mutual_info_fano_fintype
    exact Real.sqrt_nonneg _
  have hK : 1 ≤ 1 + (N.card : ℝ) ^ 2 * mutual_info_fano_fintype (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2) := by
    have := mul_nonneg (sq_nonneg (N.card : ℝ)) hφ
    linarith
  have cumulative_implication_4 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have hB : 0 ≤ poly_bounded_at ^ 2 := sq_nonneg _
  have h4 : poly_bounded_at ^ 2 * T ^ 2 ≤ poly_bounded_at ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left cumulative_implication_4 hB
  have h5 : poly_bounded_at ^ 2 * T ^ 4 ≤ poly_bounded_at ^ 2 * T ^ 4 *
      (1 + (N.card : ℝ) ^ 2 * mutual_info_fano_fintype (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2)) :=
    le_mul_of_one_le_right (by positivity) hK
  have intro_hypothesis_10 : 2 * (10 ^ 3 * poly_bounded_at ^ 2 * T ^ 4 *
      (1 + (N.card : ℝ) ^ 2 * mutual_info_fano_fintype (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2))) + 100 * poly_bounded_at ^ 2 * T ^ 2 ≤
      error_term_bound_additive_combinatorics_sieve poly_bounded_at T τ (Fintype.card I) N.card := by
    unfold error_term_bound_additive_combinatorics_sieve
    nlinarith
  unfold cone_bound_expression
  linear_combination h1 + hex + h2 + 2 * hnum + intro_hypothesis_10

end additive_combinatorics_sieve.Field
