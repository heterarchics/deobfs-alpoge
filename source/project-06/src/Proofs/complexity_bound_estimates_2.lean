import Proofs.diophantine_size_bounds
import Proofs.degree_bound_growth_iterate

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds_3
open NumberField bounded_height_framework.distance_completeness bounded_height_framework.distance_completeness.geometric_height_bound_statements bounded_height_framework.V.height_bound_roth_theorem bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor

namespace complexity_bound_inequalities

theorem bound_monotonicity_transfer {e e' : ℕ → ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℕ → ℝ → ℝ} (h : diophantine_approximation_bound_height_bound_roth_theorem e err)
    (he : ∀ g n d, e g n d ≤ e' g n d) (h_sum_bound_2 : ∀ g n d L, 0 ≤ L → err g n d L ≤ err' g n d L) :
    diophantine_approximation_bound_height_bound_roth_theorem e' err' := by
  intro g n k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  exact (h g n k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp (eval_vanishes_monotone (he _ _ _))
    fun hb b T Y W c u v h_w_lt_one hc => (hb b T Y W c u v h_w_lt_one hc).trans
      (add_le_add le_rfl (h_sum_bound_2 _ _ _ _ (log_discriminant_nonneg_height_bound_growth_estimates F)))

theorem diagonal_complexity_bound {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} {e' : ℕ → ℕ → ℕ} {err' : ℕ → ℕ → ℝ → ℝ}
    (h : diophantine_approximation_bound_height_bound_roth_theorem e err) (he : ∀ g d, e g g d ≤ e' g d) (h_sum_bound_2 : ∀ g d L, 0 ≤ L → err g g d L ≤ err' g d L) :
    geometric_height_bound_statements.generalized_height_inequality_with_error e' err' := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  exact (h g g k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp (eval_vanishes_monotone (he _ _))
    fun hb b T Y W c u v h_w_lt_one hc => (hb b T Y W c u v h_w_lt_one hc).trans
      (add_le_add le_rfl (h_sum_bound_2 _ _ _ (log_discriminant_nonneg_height_bound_growth_estimates F)))

theorem add_le_add_right_real {a b : ℕ} (L : ℝ) (h : a ≤ b) : L + a ≤ L + b := by
  gcongr

theorem log_n_le_bit_log_plus_one (N : ℕ) : Real.log N ≤ Nat.log 2 N + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h₁ : (N : ℝ) ≤ 2 ^ (Nat.log 2 N + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le
  have h₂ := Real.log_le_log (by exact_mod_cast hN) h₁
  rw [Real.log_pow] at h₂
  have h₃ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h₄ : (0 : ℝ) ≤ (Nat.log 2 N + 1 : ℕ) := Nat.cast_nonneg _
  have h₅ := mul_le_mul_of_nonneg_left h₃ h₄
  push_cast at h₂ h₅
  linarith

theorem linear_log_bound (s N d : ℕ) :
    (d : ℝ) + d * (1 + 2 * Real.log N) ≤ d * ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := by
  have h := log_n_le_bit_log_plus_one N
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hc : (2 : ℝ) + 2 * Real.log N ≤ ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := by
    push_cast
    linarith
  calc (d : ℝ) + d * (1 + 2 * Real.log N) = d * (2 + 2 * Real.log N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg d)

theorem fourteen_over_lo_bound {X T Y d : ℕ} {L : ℝ} (hL : 0 ≤ L) (h : X + T ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) + d * T ≤ (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h1 : (d : ℝ) * (1 + Real.log d) ^ X + L ≤ d * (1 + Real.log d) ^ Y + L := by
    have := pow_le_pow_right₀ hc (show X ≤ Y by omega)
    gcongr
  have h2 : (d : ℝ) ≤ d * (1 + Real.log d) ^ Y + L :=
    le_add_of_le_of_nonneg (le_mul_of_one_le_right (Nat.cast_nonneg d) (one_le_pow₀ hc)) hL
  have h3 : (X : ℝ) + T ≤ Y := by exact_mod_cast h
  generalize (d : ℝ) * (1 + Real.log d) ^ Y + L = M at h1 h2
  have hM : 0 ≤ M := (Nat.cast_nonneg d).trans h2
  rw [mul_comm (d : ℝ) T]
  calc _ ≤ X * M + T * M := by gcongr
    _ = (X + T) * M := by ring
    _ ≤ _ := by gcongr

theorem sum_leq_implies_partial_leq {S Y s x d : ℕ} (h : S + (d + 1) * (s + x + 4) ≤ Y) : S + s ≤ Y := by
  have h₁ : s ≤ (d + 1) * (s + x + 4) := (show s ≤ s + x + 4 by omega).trans (Nat.le_mul_of_pos_left _ d.succ_pos)
  generalize (d + 1) * (s + x + 4) = M at h h₁
  omega

theorem real_linear_bound_mLT {S Y s N d : ℕ} {L : ℝ} (h : S + (d + 1) * (s + 2 * Nat.log 2 N + 4) ≤ Y) :
    L + S + d * (1 + 2 * Real.log N) ≤ L + Y := by
  have h₁ := linear_log_bound s N d
  have h₂ : ((S + (d + 1) * (s + 2 * Nat.log 2 N + 4) : ℕ) : ℝ) ≤ Y := by exact_mod_cast h
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_succ] at h₂
  have hc : (0 : ℝ) ≤ ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  generalize ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) = c at h₁ h₂ hc
  nlinarith

theorem partial_sum_leq {X Y s x : ℕ} (h : X + (s + x + 4) ≤ Y) : X + s ≤ Y := by
  omega

theorem monotone_poly_log_with_extra_term {X Y s N d : ℕ} {L : ℝ} (hL : 0 ≤ L) (h : X + (s + 2 * Nat.log 2 N + 4) ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) + d + d * (1 + 2 * Real.log N) ≤
      (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have h₁ := fourteen_over_lo_bound (d := d) hL h
  have h₂ := linear_log_bound s N d
  linarith

theorem main_bound_via_induction_scheme (hB : auxiliary_inequality_chain)
    (h : diophantine_approximation_bound_height_bound_roth_theorem (fun g n d => error_schedule_ab (g + d) (log_adjusted_bound g n) + size (objective_function g + threshold_power (objective_function g) 3))
      fun g n d L => L + error_schedule_ab (g + d) (log_adjusted_bound g n) + d * (1 + 2 * Real.log (composite_bound_g_diophantine_height_bounds_5 g : ℕ))) :
    diophantine_height_bounds_3.concrete_approximation_statement :=
  bound_monotonicity_transfer h (fun g n d => sum_leq_implies_partial_leq (hB g n d).2.1) fun g n d _ _ => real_linear_bound_mLT (hB g n d).2.1

theorem bound_transfer_via_domination {F : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hFG : ∀ g d, F (g + d) g ≤ G (g + d))
    (h : diophantine_approximation_bound_height_bound_roth_theorem (fun g n d => F (g + d) n) fun g n d L => L + F (g + d) n) : height_inequality_with_specific_error G :=
  diagonal_complexity_bound h hFG fun g d L _ => add_le_add_right_real L (hFG g d)

theorem main_bound_variant_with_cost_function (hB : auxiliary_inequality_chain)
    (h : diophantine_approximation_bound_height_bound_roth_theorem (fun g n _ => auxiliary_bound_function g n + size (objective_function g + threshold_power (objective_function g) 3)) fun g n d L =>
      auxiliary_bound_function g n * (d * (1 + Real.log d) ^ auxiliary_bound_function g n + L) + d + d * (1 + 2 * Real.log (composite_bound_g_diophantine_height_bounds_5 g : ℕ))) :
    diophantine_approximation_height_bound_expression :=
  bound_monotonicity_transfer h (fun g n d => partial_sum_leq (hB g n d).1) fun g n d _ hL => monotone_poly_log_with_extra_term hL (hB g n d).1

end complexity_bound_inequalities

open complexity_bound_inequalities in
theorem module_main_result_diophantine_height_bounds_5 : complexity_bound_inequalities := fun hB =>
  ⟨fun h => have hS := main_bound_via_induction_scheme hB h
    ⟨hS, bound_transfer_via_domination (F := error_bound_a_j) (G := error_bound_g) (fun g d => (hB g g d).2.2) hS⟩, main_bound_variant_with_cost_function hB⟩

end bounded_height_framework.diophantine_height_bounds_3
