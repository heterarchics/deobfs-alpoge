module
public import Proofs.entropy_sumset_balance

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.neg_mul_log_estimates
open Finset Real entropy_sumset_definitions

def neg_mul_log_def (a b : ℝ) : ℝ := negMulLog a + negMulLog b - negMulLog (a + b)

def epsilon_theta_condition (ε θ : ℝ) : Prop :=
  0 < θ ∧ θ ≤ 1 / 16 ∧ 3 * entropy_like_function (2 * θ) ≤ ε / 1024 ∧ ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
    Real.log (256 / ε) ≤ ε / 256 * Real.log (1 / τ) ∧ θ / τ + 2 * θ ≤ 1 / 2 ∧
    2 * entropy_like_function (θ / τ + 2 * θ) ≤ ε / 256

private theorem log_linear_ineq {a s q : ℝ} (ha : 0 ≤ a) (map_4 : a ≤ s) (hq : 0 < q) :
    a * Real.log s + a * Real.log q - a * Real.log a ≤ q * s - a := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    simp only [zero_mul, add_zero, sub_zero, sub_self]
    exact mul_nonneg hq.le map_4
  · have hs : 0 < s := lt_of_lt_of_le h map_4
    have key : Real.log (q * s / a) ≤ q * s / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) h.ne', Real.log_mul hq.ne' hs.ne'] at key
    have h2 := mul_le_mul_of_nonneg_left key ha
    have e : a * (q * s / a - 1) = q * s - a := by field_simp
    rw [e] at h2
    nlinarith [h2]

private theorem log_monotone_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log a ≤ a * Real.log (a + b) := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) ha

private theorem log_one_minus_q_bound {q : ℝ} (zero_character_bounded_denominator : 0 ≤ q) (hq : q ≤ 1 / 2) :
    Real.log (1 / (1 - q)) ≤ 2 * q := by
  have h1 : 0 < 1 - q := by linarith
  have h2 := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1)
  have h3 : 1 / (1 - q) - 1 = q / (1 - q) := by field_simp; ring
  have h4 : q / (1 - q) ≤ 2 * q := by rw [div_le_iff₀ h1]; nlinarith
  linarith

theorem neg_mul_log_bound {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (zero_character_bounded_denominator : 0 < q) (integral_valued_implies_bounded_denominator : q < 1) :
    neg_mul_log_def a b ≤ a * Real.log (1 / q) + b * Real.log (1 / (1 - q)) := by
  have h1 := log_linear_ineq ha (le_add_of_nonneg_right hb) zero_character_bounded_denominator
  have h2 := log_linear_ineq hb (le_add_of_nonneg_left ha) (sub_pos.mpr integral_valued_implies_bounded_denominator)
  unfold neg_mul_log_def
  simp only [Real.negMulLog, one_div, Real.log_inv]
  nlinarith [h1, h2]

theorem neg_mul_log_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ neg_mul_log_def a b := by
  have h1 := log_monotone_mul ha hb
  have h2 := log_monotone_mul hb ha
  rw [add_comm b a] at h2
  unfold neg_mul_log_def
  simp only [Real.negMulLog]
  nlinarith [h1, h2]

private theorem neg_mul_log_sum_bound {θ p m : ℝ} (s : Finset ℤ) (n : ℕ) (hs : s.card = n) (C D : ℤ → ℝ)
    (valuation_compat_3 : ∀ k ∈ s, 0 ≤ C k) (hD0 : ∀ k ∈ s, 0 ≤ D k) (h_sum_le_height : ∀ k ∈ s, D k ≤ m) (h_siegel_exists : 0 < θ)
    (hθ : θ ≤ 1 / 16) (hp : 0 < p) (pm_intertwining : p ≤ m) (hC : ∑ k ∈ s, C k ≤ 2 * n * θ * p) :
    ∑ k ∈ s, neg_mul_log_def (C k) (D k) ≤ 2 * n * (entropy_like_function (2 * θ) * (m * entropy_like_function (p / m))) := by
  have hm : 0 < m := lt_of_lt_of_le hp pm_intertwining
  set q := 2 * θ * p / m with hq
  have zero_character_bounded_denominator : 0 < q := by positivity
  have integral_valued_implies_bounded_denominator : q ≤ 2 * θ := by rw [hq, div_le_iff₀ hm]; nlinarith
  have h_log_inverse_eq : Real.log (1 / (1 - q)) ≤ 2 * q := log_one_minus_q_bound zero_character_bounded_denominator.le (by linarith)
  have hL : 0 ≤ Real.log (1 / q) := Real.log_nonneg (by rw [le_div_iff₀ zero_character_bounded_denominator]; linarith)
  have step : ∀ k ∈ s, neg_mul_log_def (C k) (D k) ≤ C k * Real.log (1 / q) + m * (2 * q) := by
    intro k hk
    have h1 := neg_mul_log_bound (valuation_compat_3 k hk) (hD0 k hk) zero_character_bounded_denominator (by linarith)
    have h2 : D k * Real.log (1 / (1 - q)) ≤ m * (2 * q) :=
      (mul_le_mul_of_nonneg_left h_log_inverse_eq (hD0 k hk)).trans
        (mul_le_mul_of_nonneg_right (h_sum_le_height k hk) (by positivity))
    linarith
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  have hsum : ∑ k ∈ s, neg_mul_log_def (C k) (D k) ≤ (2 * n * θ * p) * Real.log (1 / q) + n * (m * (2 * q)) := by
    calc ∑ k ∈ s, neg_mul_log_def (C k) (D k) ≤ ∑ k ∈ s, (C k * Real.log (1 / q) + m * (2 * q)) := sum_le_sum step
      _ = (∑ k ∈ s, C k) * Real.log (1 / q) + n * (m * (2 * q)) := by
          rw [sum_add_distrib, ← sum_mul, sum_const, hs, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have integrality_iff_real_cast : m * (2 * q) = 4 * θ * p := by rw [hq]; field_simp; ring
  have h_log_nonneg_12 : Real.log (1 / q) = -Real.log (2 * θ) + (Real.log m - Real.log p) := by
    rw [one_div, Real.log_inv, hq, Real.log_div (by positivity) hm.ne', Real.log_mul (by positivity) hp.ne']
    ring
  have hφ1 : entropy_like_function (2 * θ) = 2 * θ * (1 + -Real.log (2 * θ)) := by unfold entropy_like_function; ring
  have hφ2 : m * entropy_like_function (p / m) = p * (1 + (Real.log m - Real.log p)) := by
    unfold entropy_like_function
    rw [Real.log_div hp.ne' hm.ne']
    field_simp
    ring
  have complexification_tensor_lift : 0 ≤ -Real.log (2 * θ) := by
    have : Real.log (2 * θ) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
    linarith
  have hL2 : 0 ≤ Real.log m - Real.log p := by
    have := Real.log_le_log hp pm_intertwining
    linarith
  rw [hφ1, hφ2]
  rw [integrality_iff_real_cast, h_log_nonneg_12] at hsum
  set L1 := -Real.log (2 * θ)
  set L2 := Real.log m - Real.log p
  have hA : 0 ≤ (n : ℝ) * θ * p * (L1 + L2) := by positivity
  have hB : 0 ≤ (n : ℝ) * θ * p * (L1 * L2) := by positivity
  nlinarith [hA, hB]

private theorem neg_mul_log_sum_bound_refined {ε θ τ p m w : ℝ} (s : Finset ℤ) (n : ℕ) (hs : s.card = n) (A B : ℤ → ℝ)
    (h_poly_coeff_nonneg : ∀ k ∈ s, 0 ≤ A k) (hB0 : ∀ k ∈ s, 0 ≤ B k) (lt_max_right : ∀ k ∈ s, A k ≤ p) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1)
    (h_siegel_exists : 0 < θ) (hθ : θ ≤ 1 / 16) (g_nonzero_tau : 0 < τ) (nonvanishing_log_representation : Real.log (256 / ε) ≤ ε / 256 * Real.log (1 / τ))
    (hξ : θ / τ + 2 * θ ≤ 1 / 2) (h_phi_eq_alpha : 2 * entropy_like_function (θ / τ + 2 * θ) ≤ ε / 256) (hp : 0 < p)
    (pm_intertwining : p ≤ m) (hw0 : 0 ≤ w) (hw : w ≤ θ) (hB : ∑ k ∈ s, B k ≤ n * m * w + 2 * n * θ * p) :
    ∑ k ∈ s, neg_mul_log_def (A k) (B k) ≤ ε / 256 * n * (m * entropy_like_function (p / m) + 2 * (m * w)) := by
  have hm : 0 < m := lt_of_lt_of_le hp pm_intertwining
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  have hφ2 : m * entropy_like_function (p / m) = p * (1 + (Real.log m - Real.log p)) := by
    unfold entropy_like_function
    rw [Real.log_div hp.ne' hm.ne']
    field_simp
    ring
  have hL2 : 0 ≤ Real.log m - Real.log p := by
    have := Real.log_le_log hp pm_intertwining
    linarith
  have sum_swap_2 : ∀ c : ℝ, 0 ≤ c → ∑ k ∈ s, A k * c ≤ n * p * c := by
    intro c hc
    calc ∑ k ∈ s, A k * c ≤ ∑ k ∈ s, p * c := sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (lt_max_right k hk) hc
      _ = n * p * c := by rw [sum_const, hs, nsmul_eq_mul]; ring
  rw [hφ2]
  rcases le_or_gt p (τ * m) with h_j_bound_2 | h_vanishing_graded
  ·
    set o := ε / 256 with ho
    have h_o_nonneg : 0 < o := by positivity
    have h_eq_image : o ≤ 1 / 2 := by rw [ho]; linarith
    have hinv : 1 / o = 256 / ε := by rw [ho]; field_simp
    have hlo : Real.log (1 / (1 - o)) ≤ 2 * o := log_one_minus_q_bound h_o_nonneg.le h_eq_image
    have h_last_bound : 0 ≤ Real.log (256 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    have step : ∀ k ∈ s, neg_mul_log_def (A k) (B k) ≤ A k * Real.log (256 / ε) + B k * (2 * o) := by
      intro k hk
      have h1 := neg_mul_log_bound (h_poly_coeff_nonneg k hk) (hB0 k hk) h_o_nonneg (by linarith)
      rw [hinv] at h1
      have h2 := mul_le_mul_of_nonneg_left hlo (hB0 k hk)
      linarith
    have hsum : ∑ k ∈ s, neg_mul_log_def (A k) (B k) ≤ n * p * Real.log (256 / ε) + (∑ k ∈ s, B k) * (2 * o) := by
      calc ∑ k ∈ s, neg_mul_log_def (A k) (B k) ≤ ∑ k ∈ s, (A k * Real.log (256 / ε) + B k * (2 * o)) := sum_le_sum step
        _ = ∑ k ∈ s, A k * Real.log (256 / ε) + (∑ k ∈ s, B k) * (2 * o) := by rw [sum_add_distrib, sum_mul]
        _ ≤ _ := by gcongr; exact sum_swap_2 _ h_last_bound
    have result_component : Real.log (1 / τ) ≤ Real.log m - Real.log p := by
      rw [← Real.log_div hm.ne' hp.ne']
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ g_nonzero_tau hp]; linarith
    have intertwining_structured_decomposition_partition_3 : p * Real.log (256 / ε) ≤ o * (p * (Real.log m - Real.log p)) := by
      have := mul_le_mul_of_nonneg_left (nonvanishing_log_representation.trans (mul_le_mul_of_nonneg_left result_component h_o_nonneg.le)) hp.le
      linarith
    have etale_lifting_3 := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ 2 * o)
    have e1 := mul_le_mul_of_nonneg_left intertwining_structured_decomposition_partition_3 hN
    have e2 : (n : ℝ) * θ * p * o ≤ n * p * o / 16 := by
      have : 0 ≤ (n : ℝ) * p * o := by positivity
      nlinarith
    have eval_rename_sum_inr_eq_aeval_map : 0 ≤ (n : ℝ) * p * o := by positivity
    nlinarith [e1, e2, eval_rename_sum_inr_eq_aeval_map, etale_lifting_3, hsum]
  ·
    set ξ := θ / τ + 2 * θ with h_xi_def
    have xi_ne_zero : 0 < ξ := by positivity
    have h_log_bound_31 : Real.log (1 / (1 - ξ)) ≤ 2 * ξ := log_one_minus_q_bound xi_ne_zero.le hξ
    have h_last_bound : 0 ≤ Real.log (1 / ξ) := Real.log_nonneg (by rw [le_div_iff₀ xi_ne_zero]; linarith)
    have step : ∀ k ∈ s, neg_mul_log_def (A k) (B k) ≤ A k * (2 * ξ) + B k * Real.log (1 / ξ) := by
      intro k hk
      have h1 := neg_mul_log_bound (h_poly_coeff_nonneg k hk) (hB0 k hk) (by linarith : (0 : ℝ) < 1 - ξ) (by linarith)
      rw [sub_sub_cancel] at h1
      have h2 := mul_le_mul_of_nonneg_left h_log_bound_31 (h_poly_coeff_nonneg k hk)
      linarith
    have hb_result : ∑ k ∈ s, B k ≤ n * (ξ * p) := by
      have h_m_theta_bound : m * θ ≤ θ / τ * p := by
        rw [div_mul_eq_mul_div, le_div_iff₀ g_nonzero_tau]; nlinarith
      have : (n : ℝ) * m * w ≤ n * (θ / τ * p) := by
        calc (n : ℝ) * m * w ≤ n * m * θ := by gcongr
          _ = n * (m * θ) := by ring
          _ ≤ _ := by gcongr
      rw [h_xi_def]; nlinarith
    have hsum : ∑ k ∈ s, neg_mul_log_def (A k) (B k) ≤ n * p * (2 * ξ) + n * (ξ * p) * Real.log (1 / ξ) := by
      calc ∑ k ∈ s, neg_mul_log_def (A k) (B k) ≤ ∑ k ∈ s, (A k * (2 * ξ) + B k * Real.log (1 / ξ)) := sum_le_sum step
        _ = ∑ k ∈ s, A k * (2 * ξ) + (∑ k ∈ s, B k) * Real.log (1 / ξ) := by rw [sum_add_distrib, sum_mul]
        _ ≤ _ := by gcongr; exact sum_swap_2 _ (by positivity)
    have hφ : entropy_like_function ξ = ξ * (1 + Real.log (1 / ξ)) := by
      unfold entropy_like_function; rw [one_div, Real.log_inv]; ring
    rw [hφ] at h_phi_eq_alpha
    have e1 : (n : ℝ) * p * (2 * ξ) + n * (ξ * p) * Real.log (1 / ξ) ≤ n * p * (2 * (ξ * (1 + Real.log (1 / ξ)))) := by
      have : 0 ≤ (n : ℝ) * p * ξ * Real.log (1 / ξ) := by positivity
      nlinarith
    have e2 : (n : ℝ) * p * (2 * (ξ * (1 + Real.log (1 / ξ)))) ≤ n * p * (ε / 256) :=
      mul_le_mul_of_nonneg_left h_phi_eq_alpha (by positivity)
    have eval_rename_sum_inr_eq_aeval_map : 0 ≤ (n : ℝ) * p * (Real.log m - Real.log p) := by positivity
    have bounded_rational_projection_from_linear_map : 0 ≤ (n : ℝ) * (m * w) := by positivity
    have bounded_height_and_index_main_implication : 0 ≤ ε / 256 := by positivity
    nlinarith [mul_nonneg bounded_height_and_index_main_implication eval_rename_sum_inr_eq_aeval_map, mul_nonneg bounded_height_and_index_main_implication bounded_rational_projection_from_linear_map]

theorem combined_neg_mul_log_bound {ε θ : ℝ} (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) (hθ : epsilon_theta_condition ε θ) (s : Finset ℤ) (n : ℕ)
    (hs : s.card = n) (A B C D : ℤ → ℝ) (p m w : ℝ) (h_poly_coeff_nonneg : ∀ k ∈ s, 0 ≤ A k) (hB0 : ∀ k ∈ s, 0 ≤ B k)
    (valuation_compat_3 : ∀ k ∈ s, 0 ≤ C k) (hD0 : ∀ k ∈ s, 0 ≤ D k) (lt_max_right : ∀ k ∈ s, A k ≤ p) (h_sum_le_height : ∀ k ∈ s, D k ≤ m)
    (hp0 : 0 ≤ p) (pm_intertwining : p ≤ m) (hw0 : 0 ≤ w) (hw : w ≤ θ) (hC : ∑ k ∈ s, C k ≤ 2 * n * θ * p)
    (hB : ∑ k ∈ s, B k ≤ n * m * w + 2 * n * θ * p) :
    ∑ k ∈ s, (neg_mul_log_def (A k) (B k) + neg_mul_log_def (C k) (D k)) ≤
      ε / 128 * n * (m * entropy_like_function (p / m) + m * w) := by
  obtain ⟨h_siegel_exists, theta_kappa_eq_one, h_theta_component, τ, g_nonzero_tau, -, nonvanishing_log_representation, hξ, h_phi_eq_alpha⟩ := hθ
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  rcases eq_or_lt_of_le hp0 with hp | hp
  · subst hp
    have hA : ∀ k ∈ s, A k = 0 := fun k hk => le_antisymm (lt_max_right k hk) (h_poly_coeff_nonneg k hk)
    have hCs : ∑ k ∈ s, C k ≤ 0 := by simpa using hC
    have hC' : ∀ k ∈ s, C k = 0 := fun k hk =>
      le_antisymm ((Finset.single_le_sum valuation_compat_3 hk).trans hCs) (valuation_compat_3 k hk)
    have hz : ∑ k ∈ s, (neg_mul_log_def (A k) (B k) + neg_mul_log_def (C k) (D k)) = 0 :=
      sum_eq_zero fun k hk => by simp [hA k hk, hC' k hk, neg_mul_log_def]
    rw [hz]
    have hm0 : 0 ≤ m := pm_intertwining
    simp only [zero_div, entropy_like_function, zero_mul, sub_zero, mul_zero, zero_add]
    positivity
  · have hm : 0 < m := lt_of_lt_of_le hp pm_intertwining
    have hCD := neg_mul_log_sum_bound s n hs C D valuation_compat_3 hD0 h_sum_le_height h_siegel_exists theta_kappa_eq_one hp pm_intertwining hC
    have hAB := neg_mul_log_sum_bound_refined s n hs A B h_poly_coeff_nonneg hB0 lt_max_right hε epsilon_minus_one_mem h_siegel_exists theta_kappa_eq_one g_nonzero_tau nonvanishing_log_representation hξ h_phi_eq_alpha hp pm_intertwining hw0 hw hB
    rw [sum_add_distrib]
    have hM : p ≤ m * entropy_like_function (p / m) := by
      have hφ2 : m * entropy_like_function (p / m) = p * (1 + (Real.log m - Real.log p)) := by
        unfold entropy_like_function
        rw [Real.log_div hp.ne' hm.ne']
        field_simp
        ring
      have hL2 : 0 ≤ Real.log m - Real.log p := by
        have := Real.log_le_log hp pm_intertwining
        linarith
      rw [hφ2]
      nlinarith
    set M := m * entropy_like_function (p / m)
    have hm_root : 0 ≤ (n : ℝ) * M := mul_nonneg hN (hp.le.trans hM)
    have h1 := mul_le_mul_of_nonneg_right h_theta_component hm_root
    have hmw : 0 ≤ (n : ℝ) * (m * w) := by positivity
    nlinarith [h1, hm_root, hmw]

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.neg_mul_log_estimates
