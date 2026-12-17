module

public import Proofs.modular_gauss_sum_operations

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace log_card_product

theorem log_card_product_bound_log_card_product : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (le_self_pow_one : ι → ℕ) [∀ i, NeZero (le_self_pow_one i)],
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (∀ i, le_self_pow_one i * E.Υ ≤ E.top) →
      Real.log (Fintype.card (∀ i, vec_mod_q E.w.D (le_self_pow_one i))) ≤ E.sc.T ^ 2 := by
  intro κ
  refine ⟨κ + 7, fun E hE => ?_⟩
  intro ι _ _ le_self_pow_one _ hι hqX
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have hP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.lower_bound_on_M
  have hP0 : (0 : ℝ) < E.P := by linarith
  have zero_character_bounded_denominator : ∀ i, (0 : ℝ) < le_self_pow_one i := fun i => Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (le_self_pow_one i)))
  have hcard : (Fintype.card (∀ i, vec_mod_q E.w.D (le_self_pow_one i)) : ℝ) = ∏ i, (le_self_pow_one i : ℝ) ^ Fintype.card E.w.D := by
    simp [Fintype.card_pi, Fintype.card_fun, ZMod.card, vec_mod_q]
  have h_log_inverse_eq : ∀ i, Real.log (le_self_pow_one i) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P := by
    intro i
    have h1 : le_self_pow_one i ≤ E.top :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne E.Υ))) (hqX i)
    calc Real.log (le_self_pow_one i) ≤ Real.log (E.top : ℕ) := Real.log_le_log (zero_character_bounded_denominator i) (by exact_mod_cast h1)
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P := by
        rw [main_structure_spectral_character_approximation.top]
        push_cast
        rw [Real.log_pow]
  have hdP : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ E.Z := by
    have h1 := Real.log_le_log (pow_pos hP0 _) E.pow_le
    rw [Real.log_pow] at h1
    exact h1.trans ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hK : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ 2 * E.Z ^ 5 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ E.Z ^ 5 by positivity)
    have h2 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ jac_det_field
    linarith
  have log_witness_bound : 0 ≤ Real.log E.P := Real.log_nonneg (by linarith)
  have h7 : 2 * E.Z ^ 5 * E.Z ≤ E.Z ^ 7 :=
    calc 2 * E.Z ^ 5 * E.Z = 2 * E.Z ^ 6 := by ring
      _ ≤ E.Z * E.Z ^ 6 := by gcongr; linarith
      _ = E.Z ^ 7 := by ring
  rw [hcard, Real.log_prod (fun i _ => (pow_pos (zero_character_bounded_denominator i) _).ne')]
  simp_rw [Real.log_pow]
  calc _ ≤ ∑ _i : ι, 2 * E.Z ^ 5 * E.Z := Finset.sum_le_sum fun i _ =>
        calc (Fintype.card E.w.D : ℝ) * Real.log (le_self_pow_one i)
            ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P) :=
              mul_le_mul_of_nonneg_left (h_log_inverse_eq i) (Nat.cast_nonneg _)
          _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by ring
          _ ≤ (2 * E.Z ^ 5) * E.Z :=
              mul_le_mul hK hdP (mul_nonneg (Nat.cast_nonneg _) log_witness_bound) (by positivity)
    _ = (Fintype.card ι : ℝ) * (2 * E.Z ^ 5 * E.Z) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ E.Z ^ κ * (2 * E.Z ^ 5 * E.Z) := mul_le_mul_of_nonneg_right hι (by positivity)
    _ ≤ E.Z ^ κ * E.Z ^ 7 := mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = E.Z ^ (κ + 7) := by rw [pow_add]
    _ ≤ E.sc.T := hE.2.1
    _ ≤ E.sc.T ^ 2 := by nlinarith

end log_card_product

end spectral_character_approximation.main_structure_spectral_character_approximation

end
