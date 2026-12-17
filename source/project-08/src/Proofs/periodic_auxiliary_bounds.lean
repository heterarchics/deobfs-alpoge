module
public import Proofs.mod_p_galois_torsion

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem

open diophantine_approximation_height_bounds Real Matrix
open scoped Classical

noncomputable def period_pair_shifted_point (Λ : PeriodPair) (p : ℕ) (t s : ℂ) : Fin 2 → ℂ :=
  ![Λ.ω₁ / 2 + t * Λ.ω₁ / p, Λ.ω₂ / 2 + (t + s) * Λ.ω₂ / p]

def auxiliary_function_conditions (Λ : PeriodPair) (p : ℕ) (l Y : ℝ) (ω : ℂ) (S : ℂ → ℂ)
    (G : (Fin 2 → ZMod p) → ℂ → ℂ) : Prop :=
  (∀ t, S (t + 1) = S t) ∧ (∀ t, ‖t‖ ≤ 1 / (8 * l) → (8 * l) ^ (-(12 * l * Y)) ≤ ‖S t‖) ∧ ∀ a,
    AnalyticOnNhd ℂ (G a) {t | |t.im| ≤ Y + 1} ∧ ∀ t : ℂ, |t.im| ≤ Y + 1 →
      ‖G a t‖ ≤ (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2) ∧
      (ω / 2 + t * ω / p + lattice_point_from_zmod_pair Λ a ∉ Λ.lattice →
        G a t = S t * Λ.weierstrassP (ω / 2 + t * ω / p + lattice_point_from_zmod_pair Λ a))

noncomputable def bilinear_combination_of_functions {p : ℕ} [NeZero p] (G G' : (Fin 2 → ZMod p) → ℂ → ℂ)
    (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (t s : ℂ) : ℂ :=
  ∑ m, c m * (G (m 0) t * G' (m 1) (t + s))

noncomputable def frequency_count (l : ℝ) (T : ℕ) : ℕ := 2 * ⌈l ^ 2 * T / l ^ 7⌉₊ + 1

noncomputable def error_bound_expression_period_pair_main_theorem (p N T : ℕ) (l w : ℝ) : ℝ :=
  p ^ 4 * (N * 2 ^ T * Real.exp l) * ((p / w) ^ 2 * Real.exp (150 * l * (l ^ 7) ^ 2)) ^ 2 + 1

noncomputable def total_error_bound_period_pair_main_theorem (p N T : ℕ) (l w : ℝ) : ℝ :=
  5 * (2 * T : ℕ) * (60 * frequency_count l T * Real.exp (-(3 * l ^ 2 * T)) +
      30 * error_bound_expression_period_pair_main_theorem p N T l w * Real.exp (-π * frequency_count l T * l ^ 7)) +
    4 * error_bound_expression_period_pair_main_theorem p N T l w * Real.exp (-l ^ 2) ^ (2 * T)

noncomputable def decay_factor_period_pair_main_theorem (p T : ℕ) (l : ℝ) : ℝ := Real.exp (-l ^ 2) / (p * (T + 1) * Real.exp (l / 100))

def iterated_deriv_directional_period_pair_main_theorem : Prop :=
  ∀ (F : (Fin 2 → ℂ) → ℂ) (x : Fin 2 → ℂ) (k : ℕ), AnalyticAt ℂ F x →
    (∀ a ≤ k, iteratedDeriv k (fun t : ℂ => F (x + t • (![1, (a : ℂ)] : Fin 2 → ℂ))) 0 = 0) →
      ∀ v, iteratedDeriv k (fun t : ℂ => F (x + t • v)) 0 = 0

def analyticity_away_from_lattice_period_pair_main_theorem_3 : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (z : Fin 2 → ℂ),
    (∀ (i : Fin 2) (a : Fin 2 → ZMod p), z i + lattice_point_from_zmod_pair Λ a ∉ Λ.lattice) → AnalyticAt ℂ (weierstrass_sum Λ c) z

def lattice_avoidance_condition : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (i : Fin 2) (u : ℂ) (a : Fin 2 → ZMod p), Odd p →
    good_basis_structure_valuation_transcendence_main Λ → ‖u‖ ≤ 1 / 4 →
      ![Λ.ω₁, Λ.ω₂] i / 2 + u * ![Λ.ω₁, Λ.ω₂] i / p + lattice_point_from_zmod_pair Λ a ∉ Λ.lattice

def cauchy_derivative_bound_period_pair_main_theorem_3 : Prop :=
  ∀ (f : ℂ → ℂ) (R B : ℝ) (k : ℕ), 0 < R → DifferentiableOn ℂ f (Metric.closedBall 0 R) →
    (∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f z‖ ≤ B) → ‖iteratedDeriv k f 0‖ ≤ k.factorial * B / R ^ k

def two_variable_analytic_bound : Prop :=
  ∀ (Φ : ℂ → ℂ → ℂ) (Y M ε r : ℝ) (n₁ n₂ : ℕ), Odd n₁ → 1 ≤ Y → 1 ≤ n₂ → 0 < r → r ≤ 1 / 2 →
    (∀ s : ℂ, ‖s‖ ≤ 1 → AnalyticOnNhd ℂ (fun t => Φ t s) {t | |t.im| ≤ Y}) →
    (∀ t : ℂ, |t.im| ≤ Y → AnalyticOnNhd ℂ (Φ t) (Metric.closedBall 0 1)) →
    (∀ t s : ℂ, |t.im| ≤ Y → ‖s‖ ≤ 1 → Φ (t + 1) s = Φ t s ∧ ‖Φ t s‖ ≤ M) →
    (∀ i < n₁, ∀ j < n₂,
      ‖Φ ((i : ℕ) / n₁) (r * Complex.exp (2 * π * Complex.I * (j : ℕ) / n₂))‖ ≤ ε) →
    ∀ t s : ℂ, |t.im| ≤ 1 / n₁ → ‖s‖ ≤ r →
      ‖Φ t s‖ ≤ 5 * n₂ * (60 * n₁ * ε + 30 * M * Real.exp (-π * n₁ * Y)) + 4 * M * r ^ n₂

def main_bound_implication_period_pair_main_theorem : Prop := dirichlet_kernel_interpolation → disk_analytic_bound → two_variable_analytic_bound

def periodicity_of_G : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (l Y : ℝ) (S : ℂ → ℂ) (G : (Fin 2 → ZMod p) → ℂ → ℂ)
    (i : Fin 2), 0 ≤ Y → auxiliary_function_conditions Λ p l Y (![Λ.ω₁, Λ.ω₂] i) S G →
      ∀ a (t : ℂ), |t.im| ≤ Y + 1 → G a (t + 1) = G (a + Pi.single i 1) t

def combined_function_properties : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (l Y B : ℝ) (S S' : ℂ → ℂ)
    (G G' : (Fin 2 → ZMod p) → ℂ → ℂ) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ), 0 ≤ Y →
    auxiliary_function_conditions Λ p l Y Λ.ω₁ S G → auxiliary_function_conditions Λ p l Y Λ.ω₂ S' G' → (∀ m, c (m + 1) = c m) →
    (∀ m, ‖c m‖ ≤ B) →
    (∀ s : ℂ, ‖s‖ ≤ 1 → AnalyticOnNhd ℂ (fun t => bilinear_combination_of_functions G G' c t s) {t | |t.im| ≤ Y}) ∧
    (∀ t : ℂ, |t.im| ≤ Y → AnalyticOnNhd ℂ (bilinear_combination_of_functions G G' c t) (Metric.closedBall 0 1)) ∧
    ∀ t s : ℂ, |t.im| ≤ Y → ‖s‖ ≤ 1 → bilinear_combination_of_functions G G' c (t + 1) s = bilinear_combination_of_functions G G' c t s ∧
      ‖bilinear_combination_of_functions G G' c t s‖ ≤ p ^ 4 * B * ((p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2)) ^ 2

def matrix_imaginary_part_cardinality_helpers : Prop := periodicity_of_G → combined_function_properties

def factorization_identity_period_pair_main_theorem : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (l Y : ℝ) (S S' : ℂ → ℂ) (G G' : (Fin 2 → ZMod p) → ℂ → ℂ)
    (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (t s : ℂ), Odd p → good_basis_structure_valuation_transcendence_main Λ → 0 ≤ Y →
    auxiliary_function_conditions Λ p l Y Λ.ω₁ S G → auxiliary_function_conditions Λ p l Y Λ.ω₂ S' G' → ‖t‖ ≤ 1 / 4 → ‖t + s‖ ≤ 1 / 4 →
      bilinear_combination_of_functions G G' c t s = S t * S' (t + s) * weierstrass_sum Λ c (period_pair_shifted_point Λ p t s)

def factorization_implication : Prop := lattice_avoidance_condition → factorization_identity_period_pair_main_theorem

def derivative_coefficient_bound_period_pair_main_theorem : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (S S' : ℂ → ℂ)
    (Φ : ℂ → ℂ → ℂ) (a k n : ℕ) (r R E σ : ℝ), Odd p → good_basis_structure_valuation_transcendence_main Λ → 1 ≤ n → 0 < R → 0 < σ →
    r ≤ 1 / n → r ≤ 1 / 4 → p * (a + 1) * R ≤ r * ‖Λ.ω₁‖ →
    (∀ t : ℂ, ‖t‖ ≤ r → σ ≤ ‖S t‖ ∧ σ ≤ ‖S' t‖) →
    (∀ t s : ℂ, |t.im| ≤ 1 / n → ‖s‖ ≤ r → ‖Φ t s‖ ≤ E) →
    (∀ t s : ℂ, ‖t‖ ≤ 1 / 4 → ‖t + s‖ ≤ 1 / 4 →
      Φ t s = S t * S' (t + s) * weierstrass_sum Λ c (period_pair_shifted_point Λ p t s)) →
      ‖directional_derivative_of_weierstrass_sum Λ c ![1, (a : ℕ)] k‖ ≤ k.factorial * E / (σ ^ 2 * R ^ k)

def main_hypothesis_bundle_set_a : Prop := analyticity_away_from_lattice_period_pair_main_theorem_3 → lattice_avoidance_condition → cauchy_derivative_bound_period_pair_main_theorem_3 → derivative_coefficient_bound_period_pair_main_theorem

def key_exponential_bound : Prop :=
  ∀ (p N T : ℕ) (l w : ℝ), 3 ≤ p → 10 ^ 8 ≤ l → 0 < w → w⁻¹ ≤ Real.exp (l / 100) →
    (p : ℝ) ≤ Real.exp (l / 100) → l ^ 15 ≤ T → T ≤ p ^ 2 → N ≤ p ^ 4 → T ^ 2 ≤ 10 ^ 13 * N →
      (5 * error_bound_expression_period_pair_main_theorem p N T l w / Real.exp (-(3 * l ^ 2 * T))) ^ (2 * (frequency_count l T * (2 * T))) <
        ((2 ^ T : ℕ) + 1 : ℝ) ^ N

def factorial_sum_bound : Prop :=
  ∀ (p N T : ℕ) (l w : ℝ), 3 ≤ p → 10 ^ 8 ≤ l → 0 < w → w⁻¹ ≤ Real.exp (l / 100) →
    (p : ℝ) ≤ Real.exp (l / 100) → l ^ 15 ≤ T → T ≤ p ^ 2 → N ≤ p ^ 4 →
      Real.exp (-l ^ 2) ≤ 1 / frequency_count l T ∧ Real.exp (-l ^ 2) ≤ 1 / (8 * l) ∧ ∀ k < T,
        k.factorial * total_error_bound_period_pair_main_theorem p N T l w /
            (((8 * l) ^ (-(12 * l * l ^ 7))) ^ 2 * decay_factor_period_pair_main_theorem p T l ^ k) < Real.exp (-(l ^ 2 * T / 10))

def period_pair_coefficient_bound : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (N T : ℕ) (l : ℝ) (S S' : ℂ → ℂ)
    (G G' : (Fin 2 → ZMod p) → ℂ → ℂ) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ),
    3 ≤ p → Odd p → 10 ^ 8 ≤ l → good_basis_structure_valuation_transcendence_main Λ → ‖Λ.ω₁‖⁻¹ ≤ Real.exp (l / 100) →
    (p : ℝ) ≤ Real.exp (l / 100) → l ^ 15 ≤ T → T ≤ p ^ 2 → N ≤ p ^ 4 →
    auxiliary_function_conditions Λ p l (l ^ 7) Λ.ω₁ S G → auxiliary_function_conditions Λ p l (l ^ 7) Λ.ω₂ S' G' →
    (∀ m, c (m + 1) = c m) → (∀ m, ‖c m‖ ≤ N * 2 ^ T * Real.exp l) →
    (∀ i < frequency_count l T, ∀ j < 2 * T, ‖bilinear_combination_of_functions G G' c ((i : ℕ) / frequency_count l T)
        (Real.exp (-l ^ 2) * Complex.exp (2 * π * Complex.I * (j : ℕ) / (2 * T : ℕ)))‖ ≤
          Real.exp (-(3 * l ^ 2 * T))) →
    ∀ a ≤ T, ∀ k < T, ‖directional_derivative_of_weierstrass_sum Λ c ![1, (a : ℕ)] k‖ < Real.exp (-(l ^ 2 * T / 10))

def main_hypothesis_bundle_set_b : Prop :=
  two_variable_analytic_bound → combined_function_properties → factorization_identity_period_pair_main_theorem → derivative_coefficient_bound_period_pair_main_theorem → factorial_sum_bound → period_pair_coefficient_bound

def main_hypothesis_bundle_set_c : Prop :=
  iterated_deriv_directional_period_pair_main_theorem → analyticity_away_from_lattice_period_pair_main_theorem_3 → lattice_avoidance_condition → scaled_floor_index_approximation → combined_function_properties →
    key_exponential_bound → period_pair_coefficient_bound → Weierstrass_shifted_analytic_bound → linear_dependence_from_vanishing_derivatives

end valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem
