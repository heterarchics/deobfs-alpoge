import Proofs.lintegral_finite_bounds
import Proofs.lintegral_divergence_pole
import Proofs.fiber_discriminant_bounds

noncomputable section

open Set Filter Topology Polynomial Bornology
open scoped LaurentSeries ENNReal

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
open discriminant_fiber_algebra

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {b : Fin k → A} {D : ℂ[X]}

private theorem power_inequality_bound_hahn_series_approximation {t u C s : ℝ} {N : ℕ} (hN : 0 < N) (ht : 0 < t) (hu : 0 ≤ u)
    (h : (t * u) ^ N ≤ C * t ^ s) : u ^ 2 ≤ max C 0 ^ (2 / N : ℝ) * t ^ (-(2 - s * (2 / N))) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h₁ : (t * u) ^ N ≤ max C 0 * t ^ s := h.trans (by gcongr; exact le_max_left _ _)
  have h₂ := Real.rpow_le_rpow (by positivity) h₁ (by positivity : (0 : ℝ) ≤ 2 / N)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hN', Real.rpow_two,
    Real.mul_rpow (le_max_right _ _) (by positivity), ← Real.rpow_mul ht.le] at h₂
  rw [neg_sub, Real.rpow_sub ht, Real.rpow_two, ← mul_div_assoc, le_div_iff₀ (by positivity), ← mul_pow, mul_comm u]
  exact h₂

private theorem sum_norm_sq_bounded (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) {T : ℂ} {M : ℝ} (h : ∀ x ∈ adjoin_element_of_sequence φ T, ‖x a / D.eval T‖ ^ 2 ≤ M) :
    ∑' x : adjoin_element_of_sequence φ T, ‖x.1 a / D.eval T‖ₑ ^ 2 ≤ ENNReal.ofReal (k * M) := by
  have hk : (adjoin_element_of_sequence φ T).encard ≤ k := by
    rw [← (hb.weighted_finsupp_set_finite T).cast_ncard_eq]
    exact_mod_cast hb.fiber_cardinality_bound_discriminant_fiber_algebra T
  calc _ ≤ ∑' _ : adjoin_element_of_sequence φ T, ENNReal.ofReal M := ENNReal.tsum_le_tsum fun x => by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (h x.1 x.2)
    _ ≤ (k : ℝ≥0∞) * ENNReal.ofReal M := by
        rw [ENNReal.tsum_set_const]
        gcongr
        exact_mod_cast hk
    _ = _ := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]

private theorem sum_norm_sq_lower_bound_hahn_series_approximation {T w : ℂ} {c : ℝ} (hc : 0 < c) (h : ∃ x ∈ adjoin_element_of_sequence φ T, c ≤ ‖w * (x a / D.eval T)‖) :
    ENNReal.ofReal (c ^ 2 / ‖w‖ ^ 2) ≤ ∑' x : adjoin_element_of_sequence φ T, ‖x.1 a / D.eval T‖ₑ ^ 2 := by
  obtain ⟨x, hx, h⟩ := h
  refine le_trans ?_ (ENNReal.le_tsum (⟨x, hx⟩ : adjoin_element_of_sequence φ T))
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← div_pow]
  rw [norm_mul] at h
  gcongr
  exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) (h.trans_eq (mul_comm _ _))

theorem order_finite_under_growth_conditions (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b)
    (h₀ : ∀ β : ℂ, ∃ (N : ℕ) (C : ℝ), 0 < N ∧ ∀ᶠ T in 𝓝[≠] β, ∀ x ∈ adjoin_element_of_sequence φ T,
      ‖(T - β) * (x a / D.eval T)‖ ^ N ≤ C * ‖T - β‖)
    (h₁ : ∃ (N : ℕ) (C : ℝ), 0 < N ∧ ∀ᶠ T in cobounded ℂ, ∀ x ∈ adjoin_element_of_sequence φ T, ‖T * (x a / D.eval T)‖ ^ N * ‖T‖ ≤ C) :
    winding_number_integral φ a D < ⊤ := by
  refine lintegral_finite_global (fun β => ?_) ?_
  · obtain ⟨N, C, hN, h⟩ := h₀ β
    refine ⟨k * max C 0 ^ (2 / N : ℝ), 2 - 1 * (2 / N), sub_lt_self _ (by positivity), ?_⟩
    filter_upwards [h, self_mem_nhdsWithin] with T h hT
    rw [mul_assoc]
    refine sum_norm_sq_bounded hb fun x hx => power_inequality_bound_hahn_series_approximation hN (norm_pos_iff.2 (sub_ne_zero.2 hT)) (norm_nonneg _) ?_
    rw [Real.rpow_one, ← norm_mul]
    exact h x hx
  · obtain ⟨N, C, hN, h⟩ := h₁
    have hN' : (0 : ℝ) < 2 / N := by positivity
    refine ⟨k * max C 0 ^ (2 / N : ℝ), 2 - -1 * (2 / N), by linarith, ?_⟩
    filter_upwards [h, tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with T h hT
    rw [mul_assoc]
    refine sum_norm_sq_bounded hb fun x hx => power_inequality_bound_hahn_series_approximation hN hT (norm_nonneg _) ?_
    rw [Real.rpow_neg_one, ← norm_mul, ← div_eq_mul_inv, le_div_iff₀ hT]
    exact h x hx

theorem order_infinite_at_pole {β : ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ T in 𝓝[≠] β, ∃ x ∈ adjoin_element_of_sequence φ T, c ≤ ‖(T - β) * (x a / D.eval T)‖) : winding_number_integral φ a D = ⊤ :=
  lintegral_eq_top_near_pole (pow_pos hc 2) (h.mono fun _ => sum_norm_sq_lower_bound_hahn_series_approximation hc)

theorem order_infinite_at_infinity {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ T in cobounded ℂ, ∃ x ∈ adjoin_element_of_sequence φ T, c ≤ ‖T * (x a / D.eval T)‖) : winding_number_integral φ a D = ⊤ :=
  lintegral_eq_top_at_infinity (pow_pos hc 2) (h.mono fun _ => sum_norm_sq_lower_bound_hahn_series_approximation hc)

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
