module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.complexity_bound_proof

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.asymptotic_existence_and_bound_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure

open Classical

theorem bound_on_main_existence_framework_3 (lattice_refinement_existence_complex_analytic_geometry pair_zmod_function_space : ℕ) (C₁ : ℝ) : ∃ C₀ : ℝ, ∃ c₀ : ℕ, ∀ C : ℝ, C₀ ≤ C → ∀ c : ℕ, c₀ ≤ c →
    ∀ (sc : sieve_parameter_context) (Θ : ℝ) (r : ℕ) (ε₁ o M a : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T → 1 ≤ r → 0 < ε₁ → 0 ≤ o → 0 ≤ M →
    0 ≤ a → a ≤ 1 →
    a * ((lattice_refinement_existence_complex_analytic_geometry : ℝ) * ((pair_zmod_function_space : ℝ) * (r : ℝ) ^ 3 * √ε₁ + zmod_equidistribution_main.sieve_decay_power sc 5 + 0 + (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) +
        zmod_equidistribution_main.sieve_decay_power sc 7) * √M) + 2 * 0 ≤ (C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + zmod_equidistribution_main.sieve_decay_power sc 9) * √M := by
  refine ⟨(lattice_refinement_existence_complex_analytic_geometry : ℝ) * pair_zmod_function_space + (lattice_refinement_existence_complex_analytic_geometry : ℝ) * |C₁|, (3 * lattice_refinement_existence_complex_analytic_geometry + 1) ^ 19683, ?_⟩
  intro C hC c hc sc Θ r ε₁ o M a hΘ hT hr hε ho hM ha0 imaginary_part_inequality
  have cast_nonneg_2 : (0 : ℝ) ≤ lattice_refinement_existence_complex_analytic_geometry := Nat.cast_nonneg _
  have twisted_period_cond : (0 : ℝ) ≤ pair_zmod_function_space := Nat.cast_nonneg _
  have valuation_compat_3 : 0 ≤ C := le_trans (by positivity) hC
  have h_case : (((3 * lattice_refinement_existence_complex_analytic_geometry + 1) ^ 19683 : ℕ) : ℝ) ≤ sc.T := by
    have h1 : (3 * lattice_refinement_existence_complex_analytic_geometry + 1) ^ 19683 ≤ c := hc
    have h2 : c < 100 ^ c := by
      first
        | exact Nat.lt_pow_self (by norm_num)
        | exact Nat.lt_pow_self (by norm_num) c
    have h3 : (100 : ℝ) ^ c ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
    calc (((3 * lattice_refinement_existence_complex_analytic_geometry + 1) ^ 19683 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast h1
      _ ≤ ((100 ^ c : ℕ) : ℝ) := by exact_mod_cast h2.le
      _ = (100 : ℝ) ^ c := by norm_cast
      _ ≤ Θ ^ c := h3
      _ ≤ sc.T := hT
  have analytic_approx : 1 ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_sum_bound_3 : ∀ k : ℕ, zmod_equidistribution_main.sieve_decay_power sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := fun k => rfl
  have hmono : ∀ x y : ℝ, x ≤ y → sc.T ^ x ≤ sc.T ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le analytic_approx h
  have bounded_height_and_index_main_implication : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [h_sum_bound_3]; exact hmono _ _ (by norm_num)
  have h_weight : zmod_equidistribution_main.sieve_decay_power sc 7 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [h_sum_bound_3]; exact hmono _ _ (by norm_num)
  have h_pow_mono : sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2187 : ℝ)) := hmono _ _ (by norm_num)
  have hs0 : 0 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  have hy0 : 0 ≤ sc.T ^ ((8 : ℝ) / 19683) := Real.rpow_nonneg valuation_subring_integral.le _
  have hy : (3 * (lattice_refinement_existence_complex_analytic_geometry : ℝ) + 1) ≤ sc.T ^ ((8 : ℝ) / 19683) := by
    have house_pow_le_pow_house : (sc.T ^ ((8 : ℝ) / 19683)) ^ (19683 : ℕ) = sc.T ^ (8 : ℕ) := by
      rw [← Real.rpow_mul_natCast valuation_subring_integral.le,
        show (8 : ℝ) / 19683 * ((19683 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle : (3 * (lattice_refinement_existence_complex_analytic_geometry : ℝ) + 1) ^ (19683 : ℕ) ≤ (sc.T ^ ((8 : ℝ) / 19683)) ^ (19683 : ℕ) := by
      rw [house_pow_le_pow_house]
      calc (3 * (lattice_refinement_existence_complex_analytic_geometry : ℝ) + 1) ^ (19683 : ℕ) = (((3 * lattice_refinement_existence_complex_analytic_geometry + 1) ^ 19683 : ℕ) : ℝ) := by norm_cast
        _ ≤ sc.T := h_case
        _ ≤ sc.T ^ (8 : ℕ) := le_self_pow₀ analytic_approx (by norm_num)
    exact (pow_le_pow_iff_left₀ (by positivity) hy0 (by norm_num)).1 hle
  have exp_neg9_bound : zmod_equidistribution_main.sieve_decay_power sc 9 = sc.T ^ ((8 : ℝ) / 19683) * sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [h_sum_bound_3, ← Real.rpow_add valuation_subring_integral]
    congr 1
    norm_num
  have hE : (lattice_refinement_existence_complex_analytic_geometry : ℝ) * (zmod_equidistribution_main.sieve_decay_power sc 5 + sc.T ^ (-(9 / 10 : ℝ)) + zmod_equidistribution_main.sieve_decay_power sc 7) ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
    calc (lattice_refinement_existence_complex_analytic_geometry : ℝ) * (zmod_equidistribution_main.sieve_decay_power sc 5 + sc.T ^ (-(9 / 10 : ℝ)) + zmod_equidistribution_main.sieve_decay_power sc 7)
        ≤ (lattice_refinement_existence_complex_analytic_geometry : ℝ) * (3 * sc.T ^ (-(1 / 2187 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) cast_nonneg_2
      _ ≤ (3 * (lattice_refinement_existence_complex_analytic_geometry : ℝ) + 1) * sc.T ^ (-(1 / 2187 : ℝ)) := by nlinarith
      _ ≤ sc.T ^ ((8 : ℝ) / 19683) * sc.T ^ (-(1 / 2187 : ℝ)) :=
          mul_le_mul_of_nonneg_right hy hs0
      _ = zmod_equidistribution_main.sieve_decay_power sc 9 := exp_neg9_bound.symm
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ (r : ℝ) ^ 3 * √ε₁ := by positivity
  have hB : (0 : ℝ) ≤ (r : ℝ) ^ 2 * o := by positivity
  have h1 : (lattice_refinement_existence_complex_analytic_geometry : ℝ) * pair_zmod_function_space * ((r : ℝ) ^ 3 * √ε₁) ≤ C * ((r : ℝ) ^ 3 * √ε₁) :=
    mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hC) hA
  have h2 : (lattice_refinement_existence_complex_analytic_geometry : ℝ) * C₁ * ((r : ℝ) ^ 2 * o) ≤ C * ((r : ℝ) ^ 2 * o) := by
    have hc1 : (lattice_refinement_existence_complex_analytic_geometry : ℝ) * C₁ ≤ C := by
      have : (lattice_refinement_existence_complex_analytic_geometry : ℝ) * C₁ ≤ (lattice_refinement_existence_complex_analytic_geometry : ℝ) * |C₁| := mul_le_mul_of_nonneg_left (le_abs_self _) cast_nonneg_2
      have : (0 : ℝ) ≤ (lattice_refinement_existence_complex_analytic_geometry : ℝ) * pair_zmod_function_space := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right hc1 hB
  have c_plus_8_le_c : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by rw [h_sum_bound_3]; exact Real.rpow_nonneg valuation_subring_integral.le _
  have hY : (lattice_refinement_existence_complex_analytic_geometry : ℝ) * ((pair_zmod_function_space : ℝ) * (r : ℝ) ^ 3 * √ε₁ + zmod_equidistribution_main.sieve_decay_power sc 5 + 0 +
        (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + zmod_equidistribution_main.sieve_decay_power sc 7) ≤
      C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + zmod_equidistribution_main.sieve_decay_power sc 9 := by
    nlinarith [h1, h2, hE]
  have hR : 0 ≤ C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + zmod_equidistribution_main.sieve_decay_power sc 9 := by
    have : 0 ≤ C * ((r : ℝ) ^ 3 * √ε₁) := mul_nonneg valuation_compat_3 hA
    have : 0 ≤ C * ((r : ℝ) ^ 2 * o) := mul_nonneg valuation_compat_3 hB
    nlinarith
  have b_mem_m : 0 ≤ √M := Real.sqrt_nonneg _
  have m_sum_le_y := mul_le_mul_of_nonneg_right hY b_mem_m
  have h_intro_14 : 0 ≤ (C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + zmod_equidistribution_main.sieve_decay_power sc 9) * √M := mul_nonneg hR b_mem_m
  rcases le_or_gt 0 ((lattice_refinement_existence_complex_analytic_geometry : ℝ) * ((pair_zmod_function_space : ℝ) * (r : ℝ) ^ 3 * √ε₁ + zmod_equidistribution_main.sieve_decay_power sc 5 + 0 +
        (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + zmod_equidistribution_main.sieve_decay_power sc 7) * √M) with h | h
  · have := mul_le_of_le_one_left h imaginary_part_inequality
    linarith
  · have := mul_nonpos_of_nonneg_of_nonpos ha0 h.le
    linarith

end spectral_character_approximation.sieve_construction_estimates.asymptotic_existence_and_bound_estimates
