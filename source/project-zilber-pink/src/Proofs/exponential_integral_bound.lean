module
public import Proofs.disjoint_support_weighted_sum

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped BigOperators
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open additive_combinatorics_sieve

namespace exponential_telescoping_bounds

theorem exp_inequality_eta {η : ℝ} (hη : η < 1) : (1 - η) * (Real.exp η - 1) ≤ η := by
  have hpos := Real.exp_pos η
  have h := Real.add_one_le_exp (-η)
  rw [Real.exp_neg] at h
  have h1 : (-η + 1) * Real.exp η ≤ (Real.exp η)⁻¹ * Real.exp η :=
    mul_le_mul_of_nonneg_right h hpos.le
  rw [inv_mul_cancel₀ hpos.ne', neg_add_eq_sub] at h1
  have h2 : (1 - η) * (Real.exp η - 1) = (1 - η) * Real.exp η - (1 - η) := by ring
  linarith

theorem telescope (g : Parameters) {m n : ℕ} (hmn : m ≤ n) :
    (1 - g.η) * (g.β * Real.exp (n * g.η) - g.β * Real.exp (m * g.η)) ≤
      ∑ i ∈ Finset.Ico m n, g.η * (g.β * Real.exp (i * g.η)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn]
    have hE : Real.exp (((n + 1 : ℕ) : ℝ) * g.η) = Real.exp (n * g.η) * Real.exp g.η := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have reduce_polynomial_identity_to_S := exp_inequality_eta (η := g.η) (by linarith [g.eta_bound_5])
    have hB : 0 < g.β * Real.exp (n * g.η) := mul_pos g.beta_pos_x (Real.exp_pos _)
    have h3 : (1 - g.η) * (g.β * Real.exp (((n + 1 : ℕ) : ℝ) * g.η) - g.β * Real.exp (n * g.η)) =
        (g.β * Real.exp (n * g.η)) * ((1 - g.η) * (Real.exp g.η - 1)) := by rw [hE]; ring
    have h4 : (g.β * Real.exp (n * g.η)) * ((1 - g.η) * (Real.exp g.η - 1)) ≤
        (g.β * Real.exp (n * g.η)) * g.η := mul_le_mul_of_nonneg_left reduce_polynomial_identity_to_S hB.le
    nlinarith

theorem integral_sum_formula (g : Parameters) {iA commuting_subalgebra_def : ℕ} (htA : commuting_subalgebra_def ≤ g.K) {a₂ : ℝ} {Q : ℕ}
    (h3 : 3 * (g.β * Real.exp (commuting_subalgebra_def * g.η)) ≤ Q * (g.β * Real.exp (iA * g.η)))
    (ha : g.β * Real.exp (commuting_subalgebra_def * g.η) ≤ a₂) :
    (g.interval_indicator_function iA commuting_subalgebra_def).power_param (g.β * Real.exp (commuting_subalgebra_def * g.η)) a₂ Q =
      ∑ i ∈ Finset.Ico iA commuting_subalgebra_def, g.η * (g.β * Real.exp (i * g.η)) := by
  have h_coeff_sum_eq : Finset.Ico iA commuting_subalgebra_def = (Finset.range g.K).filter (fun i => iA ≤ i ∧ i < commuting_subalgebra_def) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
  rw [h_coeff_sum_eq, CoefficientData.power_param, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have htop : 0 < g.β * Real.exp (commuting_subalgebra_def * g.η) := mul_pos g.beta_pos_x (Real.exp_pos _)
  have ha0 : 0 ≤ a₂ := le_trans htop.le ha
  by_cases hA : iA ≤ i ∧ i < commuting_subalgebra_def
  · have hmono : g.β * Real.exp (iA * g.η) ≤ g.β * Real.exp (i * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA.1) g.h_eta_pos_3.le)) g.beta_pos_x.le
    have beta_exp_ineq : g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (commuting_subalgebra_def * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA.2.le) g.h_eta_pos_3.le)) g.beta_pos_x.le
    have h_filter_eq : 3 * (g.β * Real.exp (commuting_subalgebra_def * g.η)) / (Q : ℝ) ≤ g.β * Real.exp (i * g.η) := by
      rcases Nat.eq_zero_or_pos Q with hQ | hQ
      · subst hQ; simp only [Nat.cast_zero, div_zero]; exact (mul_pos g.beta_pos_x (Real.exp_pos _)).le
      · have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
        rw [div_le_iff₀ hQ']
        nlinarith
    rw [if_pos h_filter_eq, if_pos hA]
    simp only [Parameters.interval_indicator_function, if_pos hA, Nat.cast_one, one_mul, NNReal.coe_one, mul_one]
    rw [min_eq_left (le_trans beta_exp_ineq ha)]
  · rw [if_neg hA]
    split_ifs
    · simp only [Parameters.interval_indicator_function, if_neg hA, Nat.cast_zero, zero_mul, min_eq_left ha0, mul_zero]
    · rfl

end exponential_telescoping_bounds

theorem integral_bounds_field_galois_approximation (g : Parameters) {iA commuting_subalgebra_def : ℕ} (htA : commuting_subalgebra_def ≤ g.K) {a₂ : ℝ} {Q : ℕ}
    (h3 : 3 * (g.β * Real.exp (commuting_subalgebra_def * g.η)) ≤ Q * (g.β * Real.exp (iA * g.η)))
    (ha : g.β * Real.exp (commuting_subalgebra_def * g.η) ≤ a₂) :
    (1 - g.η) * (g.β * Real.exp (commuting_subalgebra_def * g.η) - g.β * Real.exp (iA * g.η)) ≤
        (g.interval_indicator_function iA commuting_subalgebra_def).power_param (g.β * Real.exp (commuting_subalgebra_def * g.η)) a₂ Q ∧
      0 ≤ (g.interval_indicator_function iA commuting_subalgebra_def).power_param (g.β * Real.exp (commuting_subalgebra_def * g.η)) a₂ Q := by
  rw [exponential_telescoping_bounds.integral_sum_formula g htA h3 ha]
  refine ⟨?_, Finset.sum_nonneg fun i _ => ?_⟩
  · rcases le_total iA commuting_subalgebra_def with h | h
    · exact exponential_telescoping_bounds.telescope g h
    · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
      have hle : g.β * Real.exp (commuting_subalgebra_def * g.η) ≤ g.β * Real.exp (iA * g.η) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) g.h_eta_pos_3.le)) g.beta_pos_x.le
      have h1 : 0 ≤ 1 - g.η := by linarith [g.eta_bound_5]
      exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
  · exact mul_nonneg g.h_eta_pos_3.le (mul_nonneg g.beta_pos_x.le (Real.exp_pos _).le)

end additive_combinatorics_sieve.Field.field_galois_approximation
