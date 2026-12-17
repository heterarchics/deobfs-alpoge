module

public import Proofs.smoothed_log_lipschitz

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter

variable {Γ : Type*} [Fintype Γ] {sh : Γ → ℕ → ℝ}

theorem valid_smoothing_weights.entry_le_one (h : valid_smoothing_weights sh) (c : Γ) (p : ℕ) : sh c p ≤ 1 :=
  (Finset.single_le_sum (fun c' _ => h.1 c' p) (Finset.mem_univ c)).trans (h.2.1 p)

theorem congruence_additive_combinatorics_sieve_2 {a b : ℕ → ℝ} (hab : ∀ p, p.Prime → a p = b p) :
    weighted_log_sum_additive_combinatorics_sieve a = weighted_log_sum_additive_combinatorics_sieve b := by
  funext X
  unfold weighted_log_sum_additive_combinatorics_sieve
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hab p (Finset.mem_filter.1 hp).2]

theorem congruence_additive_combinatorics_sieve_3 {a b : ℕ → ℝ} (α : ℝ) (hab : ∀ p, p.Prime → a p = b p) :
    third_order_smoothed_derivative a α = third_order_smoothed_derivative b α := by
  unfold third_order_smoothed_derivative smoothed_log_integral
  rw [congruence_additive_combinatorics_sieve_2 hab]

theorem unit_value : third_order_smoothed_derivative (fun _ => 1) 1 = specific_real_function_via_integral_transform := by
  unfold third_order_smoothed_derivative specific_real_function_via_integral_transform smoothed_log_integral log_transformed_prime_integral
    weighted_log_sum_additive_combinatorics_sieve chebyshev_theta_sum
  simp only [one_mul]

theorem valid_smoothing_weights.prime_defect_in_unit_interval (h : valid_smoothing_weights sh) (p : ℕ) :
    0 ≤ (if p.Prime then 1 - ∑ c, sh c p else 0) ∧
      (if p.Prime then 1 - ∑ c, sh c p else 0) ≤ 1 := by
  split_ifs
  · exact ⟨by linarith [h.2.1 p], by linarith [Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => h.1 c p]⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem valid_smoothing_weights.prime_defect_finite_support (h : valid_smoothing_weights sh) :
    (Function.support fun p : ℕ => if p.Prime then 1 - ∑ c, sh c p else 0).Finite := by
  refine h.2.2.subset fun p hp => ?_
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
  exact ⟨hp.1, fun h1 => hp.2 (by rw [h1]; ring)⟩

theorem decomposition_formula_additive_combinatorics_sieve [Nonempty Γ] (h : valid_smoothing_weights sh) {t : ℝ} (ht : 0 ≤ t) :
    specific_real_function_via_integral_transform t = ∑ c, third_order_smoothed_derivative (sh c) (1 / Fintype.card Γ) t +
      third_order_smoothed_derivative (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) 0 t := by
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hsum := additive_over_finset_additive_combinatorics_sieve (ι := Option Γ) Finset.univ
    (a := fun i => Option.elim i (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) sh)
    (α := fun i => Option.elim i 0 fun _ => 1 / (Fintype.card Γ : ℝ))
    (fun i p => by cases i <;> simp only [Option.elim] <;> first | exact (h.prime_defect_in_unit_interval p).1 | exact h.1 _ p)
    (fun i p => by cases i <;> simp only [Option.elim] <;> first | exact (h.prime_defect_in_unit_interval p).2 | exact h.entry_le_one _ p)
    (fun i => by cases i <;> simp only [Option.elim] <;> first | exact le_rfl | positivity)
    (fun i => by
      cases i <;> simp only [Option.elim]
      · exact zero_le_one
      · rw [div_le_one hn]
        exact_mod_cast Fintype.card_pos)
    ht
  simp only [Fintype.sum_option, Option.elim] at hsum
  have hα : (0 : ℝ) + ∑ _c : Γ, 1 / (Fintype.card Γ : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, zero_add, mul_one_div_cancel hn.ne']
  rw [hα, congruence_additive_combinatorics_sieve_3 1 (b := fun _ => 1) (fun p hp => by simp [hp]),
    unit_value] at hsum
  rw [hsum, add_comm]

end additive_combinatorics_sieve
