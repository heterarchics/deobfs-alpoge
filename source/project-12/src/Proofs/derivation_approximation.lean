import Proofs.delta_derivative_ratios
import Proofs.approximation_valuation_norm

noncomputable section
namespace bounded_height_framework.valuation_derivation_core.derivation_approximation_bounds
open bounded_height_framework.derivation_valuation_complex

variable {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)

def approx_delta (f f' : F) (r : Γ) : Prop := w (δ f - f') ≤ r

variable {w δ}

theorem weighted_identity_is_identity (ap : approximation_sequence 2 w δ) : δ 0 = 0 := by
  have a := ap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, Valuation.map_zero] at a
  exact (Valuation.zero_iff w).1 (le_antisymm a zero_le')

theorem delta_approx_self (f : F) (r : Γ) : approx_delta w δ f (δ f) r := by
  simp only [approx_delta, sub_self, Valuation.map_zero]; exact zero_le'

theorem approx_bound_monotone_derivation_approximation_bounds {f f' : F} {r r' : Γ} (h : approx_delta w δ f f' r) (hr : r ≤ r') : approx_delta w δ f f' r' := h.trans hr

theorem approx_add_derivation_approximation_bounds (ap : approximation_sequence 2 w δ) {f g f' g' : F} {r : Γ} (h1 : approx_delta w δ f f' r) (h2 : approx_delta w δ g g' r)
    (hf : w 2 * w f ≤ r) (hg : w 2 * w g ≤ r) : approx_delta w δ (f + g) (f' + g') r := by
  have a := ap.add f g
  rw [Nat.cast_ofNat] at a
  have e : δ (f + g) - (f' + g') = (δ (f + g) - δ f - δ g) + (δ f - f') + (δ g - g') := by ring
  unfold approx_delta; rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (a.trans ?_) h1)) h2)
  rcases le_total (w f) (w g) with h | h
  · rw [max_eq_right h]; exact hg
  · rw [max_eq_left h]; exact hf

theorem approx_mul_derivation_approximation_bounds (ap : approximation_sequence 2 w δ) {f g f' g' : F} {r1 r2 r : Γ} (h1 : approx_delta w δ f f' r1) (h2 : approx_delta w δ g g' r2)
    (h : w 2 * (w f * w g) ≤ r) (hf : w f * r2 ≤ r) (hg : w g * r1 ≤ r) :
    approx_delta w δ (f * g) (f * g' + g * f') r := by
  have a := ap.mul f g
  rw [Nat.cast_ofNat] at a
  have e : δ (f * g) - (f * g' + g * f') =
      (δ (f * g) - f * δ g - g * δ f) + f * (δ g - g') + g * (δ f - f') := by ring
  unfold approx_delta; rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (a.trans h) ?_)) ?_)
  · rw [w.map_mul]; exact (mul_le_mul_right h2 _).trans hf
  · rw [w.map_mul]; exact (mul_le_mul_right h1 _).trans hg

theorem approx_neg_derivation_approximation_bounds (ap : approximation_sequence 2 w δ) {f f' : F} {r : Γ} (h1 : approx_delta w δ f f' r) (hf : w 2 * w f ≤ r) :
    approx_delta w δ (-f) (-f') r := by
  have a := ap.add f (-f)
  rw [Nat.cast_ofNat, add_neg_cancel, weighted_identity_is_identity ap, Valuation.map_neg, max_self] at a
  have e : δ (-f) - -f' = -(0 - δ f - δ (-f)) - (δ f - f') := by ring
  unfold approx_delta; rw [e]
  refine (w.map_sub _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]; exact a.trans hf

theorem approx_sub_derivation_approximation_bounds (ap : approximation_sequence 2 w δ) {f g f' g' : F} {r : Γ} (h1 : approx_delta w δ f f' r) (h2 : approx_delta w δ g g' r)
    (hf : w 2 * w f ≤ r) (hg : w 2 * w g ≤ r) : approx_delta w δ (f - g) (f' - g') r := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact approx_add_derivation_approximation_bounds ap h1 (approx_neg_derivation_approximation_bounds ap h2 hg) hf (by rwa [Valuation.map_neg])

theorem approx_congruence_derivation_approximation_bounds {f g f' g' : F} {r : Γ} (h : approx_delta w δ f f' r) (e : f = g) (e' : f' = g') : approx_delta w δ g g' r := by
  subst e e'; exact h

section lift_growth_bounds_height_bound_implication_chain
variable {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1)
include hε hμ

theorem mu_squared_le_mu : μ ^ 2 ≤ μ := by rw [sq]; exact mul_le_of_le_one_right' hμ
theorem mu_squared_le_one : μ ^ 2 ≤ 1 := (mu_squared_le_mu hε hμ).trans hμ
theorem two_le_mu : w 2 ≤ μ := hε.trans (mu_squared_le_mu hε hμ)

theorem fourth_power_approx (ap : approximation_sequence 2 w δ) {x b : F} (hx : w x ≤ 1) (hb : w b ≤ 1) (hxb : w (x - b) ≤ μ) :
    w (x ^ 4 - b ^ 4) ≤ μ ^ 2 ∧
      approx_delta w δ (x ^ 4 - b ^ 4) (4 * x ^ 3 * δ x - 4 * b ^ 3 * δ b) (w 2 * μ ^ 2) := by
  have f1 := two_le_mu hε hμ
  have f2 := mu_squared_le_mu hε hμ
  have e1 : ∀ y : F, w y ≤ 1 → w 2 * w y ≤ w 2 := fun y hy => mul_le_of_le_one_right' hy
  have h_bound_6 : w (x + b) ≤ μ := by
    rw [show x + b = (x - b) + 2 * b by ring]
    refine (w.map_add _ _).trans (max_le hxb ?_)
    rw [w.map_mul]; exact (mul_le_of_le_one_right' hb).trans f1
  have weight_sq_bound : w (x * x + b * b) ≤ μ ^ 2 := by
    rw [show x * x + b * b = (x - b) * (x - b) + 2 * (x * b) by ring]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [w.map_mul, sq]; exact mul_le_mul' hxb hxb
    · rw [w.map_mul, w.map_mul]; exact (mul_le_of_le_one_right' (mul_le_one' hx hb)).trans hε
  have bQ : w ((x + b) * (x * x + b * b)) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_mul' h_bound_6 weight_sq_bound).trans (mul_le_of_le_one_left' hμ)
  have conditional_selector : w ((x - b) * ((x + b) * (x * x + b * b))) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_mul' hxb bQ).trans (mul_le_of_le_one_left' hμ)
  have ex : x ^ 4 - b ^ 4 = (x - b) * ((x + b) * (x * x + b * b)) := by ring
  refine ⟨ex ▸ conditional_selector, ?_⟩
  have d1 : approx_delta w δ (x - b) (δ x - δ b) (w 2) :=
    approx_sub_derivation_approximation_bounds ap (delta_approx_self _ _) (delta_approx_self _ _) (e1 _ hx) (e1 _ hb)
  have d2 : approx_delta w δ (x + b) (δ x + δ b) (w 2) :=
    approx_add_derivation_approximation_bounds ap (delta_approx_self _ _) (delta_approx_self _ _) (e1 _ hx) (e1 _ hb)
  have derivation_exists : ∀ y : F, w y ≤ 1 → approx_delta w δ (y * y) (y * δ y + y * δ y) (w 2) := fun y hy =>
    approx_mul_derivation_approximation_bounds ap (delta_approx_self _ 0) (delta_approx_self _ 0) (mul_le_of_le_one_right' (mul_le_one' hy hy))
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have two_le_W3_two_pow_2 : approx_delta w δ (x * x + b * b) ((x * δ x + x * δ x) + (b * δ b + b * δ b)) (w 2) :=
    approx_add_derivation_approximation_bounds ap (derivation_exists x hx) (derivation_exists b hb) (e1 _ (by rw [w.map_mul]; exact mul_le_one' hx hx))
      (e1 _ (by rw [w.map_mul]; exact mul_le_one' hb hb))
  have complex_sum_le := approx_mul_derivation_approximation_bounds ap d2 two_le_W3_two_pow_2 (r := w 2 * μ)
    (mul_le_mul_right ((mul_le_mul' h_bound_6 (weight_sq_bound.trans (mu_squared_le_one hε hμ))).trans (mul_one μ).le) _)
    (by rw [mul_comm]; exact mul_le_mul_right h_bound_6 _)
    (by rw [mul_comm]; exact mul_le_mul_right (weight_sq_bound.trans f2) _)
  have derivation_six_is_zero := approx_mul_derivation_approximation_bounds ap d1 complex_sum_le (r := w 2 * μ ^ 2)
    (mul_le_mul_right (by rw [← w.map_mul]; exact conditional_selector) _)
    ((mul_le_mul_left hxb _).trans (by rw [sq, mul_left_comm]))
    (by rw [mul_comm]; exact mul_le_mul_right bQ _)
  exact approx_congruence_derivation_approximation_bounds derivation_six_is_zero ex.symm (by ring)
end lift_growth_bounds_height_bound_implication_chain

theorem delta_one_bound_derivation_approximation_bounds (ap : approximation_sequence 2 w δ) : w (δ 1) ≤ w 2 := by
  have a := ap.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, Valuation.map_one] at a
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at a

section core
variable {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1)
include hε hμ

theorem polynomial_identity_weight_bound (ap : approximation_sequence 2 w δ) (h_pow_le_pow_6 : (2 : F) ≠ 0) {b P P' coefficientwise_derivation_on_polynomial w_coefficient : F} (hb : w b ≤ 1)
    (conditional_selector : w P ≤ μ ^ 2) (h_wp_le_mu : w P' ≤ μ ^ 2) (hP : approx_delta w δ P coefficientwise_derivation_on_polynomial (w 2 * μ ^ 2))
    (hP' : approx_delta w δ P' w_coefficient (w 2 * μ ^ 2)) (key : (P - P') * (P - P') + 2 * ((P - P' - 1) * P' + P * b ^ 4) = 0) :
    w ((P - P') * (coefficientwise_derivation_on_polynomial - w_coefficient) + ((P - P' - 1) * w_coefficient + P' * ((coefficientwise_derivation_on_polynomial - w_coefficient) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * coefficientwise_derivation_on_polynomial)) +
      ((P - P' - 1) * P' + P * b ^ 4)) ≤ w 2 * μ ^ 2 := by
  have one := mu_squared_le_one hε hμ
  have e1 : ∀ {y : F}, w y ≤ μ ^ 2 → w 2 * w y ≤ w 2 * μ ^ 2 := fun h => mul_le_mul_right h _
  have h_mu_sq_le_one : w 2 * μ ^ 2 ≤ w 2 := mul_le_of_le_one_right' one
  have lifted_point_value : approx_delta w δ (P - P') (coefficientwise_derivation_on_polynomial - w_coefficient) (w 2 * μ ^ 2) := approx_sub_derivation_approximation_bounds ap hP hP' (e1 conditional_selector) (e1 h_wp_le_mu)
  have factorial_bound_le : w (P - P') ≤ μ ^ 2 := (w.map_sub _ _).trans (max_le conditional_selector h_wp_le_mu)
  have h_schmidt_subspace : approx_delta w δ (P - P' - 1) ((coefficientwise_derivation_on_polynomial - w_coefficient) - δ 1) (w 2) :=
    approx_sub_derivation_approximation_bounds ap (approx_bound_monotone_derivation_approximation_bounds lifted_point_value h_mu_sq_le_one) (delta_approx_self 1 _) (mul_le_of_le_one_right' (factorial_bound_le.trans one))
      (by rw [Valuation.map_one, mul_one])
  have h_parity_le_mu : w (P - P' - 1) ≤ 1 := (w.map_sub _ _).trans (max_le (factorial_bound_le.trans one) w.map_one.le)
  have dA : approx_delta w δ ((P - P' - 1) * P') ((P - P' - 1) * w_coefficient + P' * ((coefficientwise_derivation_on_polynomial - w_coefficient) - δ 1)) (w 2 * μ ^ 2) :=
    approx_mul_derivation_approximation_bounds ap h_schmidt_subspace hP' (mul_le_mul_right ((mul_le_of_le_one_left' h_parity_le_mu).trans h_wp_le_mu) _)
      (mul_le_of_le_one_left' h_parity_le_mu) (by rw [mul_comm]; exact e1 h_wp_le_mu)
  have derivation_exists : approx_delta w δ (b * b) (b * δ b + b * δ b) (w 2) :=
    approx_mul_derivation_approximation_bounds ap (delta_approx_self _ 0) (delta_approx_self _ 0) (mul_le_of_le_one_right' (mul_le_one' hb hb))
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have tower_function_growth_tower_construction : w (b * b) ≤ 1 := by rw [w.map_mul]; exact mul_le_one' hb hb
  have main_theorem_chain_3_main_implication_chains := approx_mul_derivation_approximation_bounds ap derivation_exists derivation_exists (mul_le_of_le_one_right' (mul_le_one' tower_function_growth_tower_construction tower_function_growth_tower_construction))
    (mul_le_of_le_one_left' tower_function_growth_tower_construction) (mul_le_of_le_one_left' tower_function_growth_tower_construction)
  have two_le_W3_two_pow_2 : approx_delta w δ (b ^ 4) (4 * b ^ 3 * δ b) (w 2) := approx_congruence_derivation_approximation_bounds main_theorem_chain_3_main_implication_chains (by ring) (by ring)
  have h_pow_le_one_3 : w (b ^ 4) ≤ 1 := by rw [Valuation.map_pow]; exact pow_le_one' hb 4
  have d_a_param : approx_delta w δ (P * b ^ 4) (P * (4 * b ^ 3 * δ b) + b ^ 4 * coefficientwise_derivation_on_polynomial) (w 2 * μ ^ 2) :=
    approx_mul_derivation_approximation_bounds ap hP two_le_W3_two_pow_2 (mul_le_mul_right ((mul_le_of_le_one_right' h_pow_le_one_3).trans conditional_selector) _)
      (by rw [mul_comm]; exact e1 conditional_selector) (mul_le_of_le_one_left' h_pow_le_one_3)
  have A_j_is_valid_bound : w ((P - P' - 1) * P') ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_of_le_one_left' h_parity_le_mu).trans h_wp_le_mu
  have le_power_sum_bound : w (P * b ^ 4) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_of_le_one_right' h_pow_le_one_3).trans conditional_selector
  have cone_membership_divisibility := approx_add_derivation_approximation_bounds ap dA d_a_param (e1 A_j_is_valid_bound) (e1 le_power_sum_bound)
  have bG : w ((P - P' - 1) * P' + P * b ^ 4) ≤ μ ^ 2 := (w.map_add _ _).trans (max_le A_j_is_valid_bound le_power_sum_bound)
  have h_product_identity : (P - P') * (P - P') = -(2 * ((P - P' - 1) * P' + P * b ^ 4)) := by linear_combination key
  have h_w_identity : w ((P - P') * (P - P')) = w 2 * w ((P - P' - 1) * P' + P * b ^ 4) := by
    rw [h_product_identity, Valuation.map_neg, w.map_mul]
  have h_schmidt_conditions : approx_delta w δ ((P - P') * (P - P')) ((P - P') * δ (P - P') + (P - P') * δ (P - P'))
      (w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) :=
    approx_mul_derivation_approximation_bounds ap (delta_approx_self _ 0) (delta_approx_self _ 0) (by rw [← w.map_mul, h_w_identity])
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have d2 : approx_delta w δ 2 2 (w 2 * w 2) := by have := ap.prime; rw [Nat.cast_ofNat] at this; exact this
  have h_log_deriv := approx_mul_derivation_approximation_bounds ap d2 (delta_approx_self ((P - P' - 1) * P' + P * b ^ 4) 0)
    (r := w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) le_rfl
    (by rw [mul_zero]; exact zero_le') (le_of_eq (by rw [mul_comm, mul_assoc]))
  have multi_convolution_from_vector := approx_add_derivation_approximation_bounds ap h_schmidt_conditions h_log_deriv (le_of_eq (by rw [h_w_identity])) (le_of_eq (by rw [w.map_mul]))
  unfold approx_delta at multi_convolution_from_vector
  rw [key, weighted_identity_is_identity ap, zero_sub, Valuation.map_neg] at multi_convolution_from_vector
  have hc : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_pow_le_pow_6
  have hY : w ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) ≤
      w 2 * μ ^ 2 := by
    have e : (P - P') * δ (P - P') + (P - P') * δ (P - P') +
        (2 * δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4) * 2) =
        2 * ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) := by ring
    rw [e, w.map_mul] at multi_convolution_from_vector
    calc _ = (w 2)⁻¹ * (w 2 * _) := (inv_mul_cancel_left₀ hc _).symm
      _ ≤ (w 2)⁻¹ * (w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) := mul_le_mul_right multi_convolution_from_vector _
      _ = w 2 * w ((P - P' - 1) * P' + P * b ^ 4) := inv_mul_cancel_left₀ hc _
      _ ≤ w 2 * μ ^ 2 := e1 bG
  have e : (P - P') * (coefficientwise_derivation_on_polynomial - w_coefficient) + ((P - P' - 1) * w_coefficient + P' * ((coefficientwise_derivation_on_polynomial - w_coefficient) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * coefficientwise_derivation_on_polynomial)) +
      ((P - P' - 1) * P' + P * b ^ 4) =
      ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) -
      (P - P') * (δ (P - P') - (coefficientwise_derivation_on_polynomial - w_coefficient)) -
      (δ ((P - P' - 1) * P' + P * b ^ 4) - ((P - P' - 1) * w_coefficient + P' * ((coefficientwise_derivation_on_polynomial - w_coefficient) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * coefficientwise_derivation_on_polynomial))) := by
    ring
  rw [e]
  refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans (max_le hY ?_)) cone_membership_divisibility)
  rw [w.map_mul]; exact (mul_le_of_le_one_left' (factorial_bound_le.trans one)).trans lifted_point_value
end core

theorem real_power_identity (q : ℝ) (n m : ℕ) (h : q * n = m) : bounded_height_framework.valuation_derivation_core.pair_lift_map q ^ n = (1 / 2) ^ m := by
  rw [bounded_height_framework.valuation_derivation_core.pair_lift_map, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]
theorem neg_power_of_two_positive (q : ℝ) : 0 < bounded_height_framework.valuation_derivation_core.pair_lift_map q := Real.rpow_pos_of_pos two_pos _

section star
open bounded_height_framework.valuation_derivation_core bounded_height_framework.valuation_derivation_core.delta_derivative_ratios
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F

theorem weight_bound_quadratic_minus_correction (ap : approximation_sequence 2 w δ) (h_pow_le_pow_6 : (2 : F) ≠ 0) {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1) {a : Fin 4 → F}
    (eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (one : a 3 = 1) (ne : ∀ i, a i ≠ 0) (le : ∀ i, w (a i) ≤ 1)
    (h1 : w (element_a2_minus_one a) ≤ μ) (h_coeff_eq_9 : w (element_a0_minus_a1 a) ≤ μ) : w (quartic_expression a ^ 2 / 2 - specific_cross_term δ a) ≤ w 2 * μ ^ 2 := by
  have opaque_ten_hypothesis_implication_chain : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by rw [one] at eq; simpa using eq
  obtain ⟨conditional_selector, coefficientwise_derivation_on_polynomial⟩ := fourth_power_approx hε hμ ap (le 0) (le 1) h_coeff_eq_9
  obtain ⟨h_wp_le_mu, w_coefficient⟩ := fourth_power_approx hε hμ ap (le 2) w.map_one.le h1
  have core := polynomial_identity_weight_bound hε hμ ap h_pow_le_pow_6 (le 1) conditional_selector h_wp_le_mu coefficientwise_derivation_on_polynomial w_coefficient (by linear_combination opaque_ten_hypothesis_implication_chain)
  have hh' : specific_cross_term δ a = 4 * (a 0 ^ 7 * δ (a 0) + 1 ^ 7 * δ 1 - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) := by
    have n0 := ne 0; have n1 := ne 1; have norm_of_two_eq_half := ne 2
    simp only [delta_derivative_ratios.specific_cross_term, delta_derivative_ratios.pair_sup, one]
    field_simp
  have two_mul_inv : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h_pow_le_pow_6
  set P := a 0 ^ 4 - a 1 ^ 4
  set P' := a 2 ^ 4 - 1 ^ 4
  have e : quartic_expression a ^ 2 / 2 - specific_cross_term δ a = -(((P - P') * ((4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)) -
      (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1)) + ((P - P' - 1) * (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1) +
      P' * (((4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)) - (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1)) - δ 1) +
      (P * (4 * a 1 ^ 3 * δ (a 1)) + a 1 ^ 4 * (4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)))) +
      ((P - P' - 1) * P' + P * a 1 ^ 4)) - 3 * δ 1 * P') := by
    rw [hh', quartic_expression]
    simp only [P, P']
    linear_combination (2 : F)⁻¹ * opaque_ten_hypothesis_implication_chain - ((a 0 ^ 4 - a 1 ^ 4 - (a 2 ^ 4 - 1 ^ 4) - 1) * (a 2 ^ 4 - 1 ^ 4) +
      (a 0 ^ 4 - a 1 ^ 4) * a 1 ^ 4) * two_mul_inv
  rw [e, Valuation.map_neg]
  refine (w.map_sub _ _).trans (max_le core ?_)
  have weight_vector_root_height_bounds_3_3 : w (3 : F) ≤ 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num]
    exact (w.map_add _ _).trans (max_le w.map_one.le ((hε.trans (mu_squared_le_one hε hμ))))
  rw [w.map_mul, w.map_mul]
  calc w 3 * w (δ 1) * w P' ≤ 1 * w 2 * μ ^ 2 := mul_le_mul' (mul_le_mul' weight_vector_root_height_bounds_3_3 (delta_one_bound_derivation_approximation_bounds ap)) h_wp_le_mu
    _ = w 2 * μ ^ 2 := by rw [one_mul]

theorem valuation_bound_quadratic_minus_correction {D : Derivation K F F} {a : Fin 4 → F} {la : K} (S : complex_structure_derivation_valuation_complex 2 K F D) (hw : S.base_valuation ∈ height_bound_system K (a 1))
    (hs : mirror_pair_structure D a la) (h2 : ‖(2 : K)‖ = 1 / 2)
    {μ : ℝ} (hμ : pair_lift_map (1 / 4) ≤ μ) (hμ1 : μ ≤ 1) (h1 : Le K (a 1) (element_a2_minus_one a) μ) (h_coeff_eq_9 : Le K (a 1) (element_a0_minus_a1 a) μ)
    (c : K) (hc : μ ≤ ‖c‖) :
    S.base_valuation (quartic_expression a ^ 2 / 2 - specific_cross_term S.δ0 a) ≤ S.base_valuation (ι (2 * c ^ 2)) := by
  have nm := hw.1
  have choice_alpha_exponential_bound : ι 2 = (2 : F) := map_ofNat ι 2
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
    rw [← choice_alpha_exponential_bound]; exact (map_ne_zero ι).2 (fun h => by rw [h, norm_zero] at h2; norm_num at h2)
  have le : ∀ i, S.base_valuation (a i) ≤ 1 := fun i => by
    have := (hs.le i i).1 _ hw 1 (by rw [norm_one])
    rwa [map_one, Valuation.map_one] at this
  have decompose_height4_element : (1 / 2 : ℝ) ≤ μ ^ 4 := by
    have := pow_le_pow_left₀ (neg_power_of_two_positive _).le hμ 4
    rwa [real_power_identity _ 4 1 (by norm_num), pow_one] at this
  have m0 : 0 ≤ μ := (neg_power_of_two_positive _).le.trans hμ
  rcases le_or_gt ‖c‖ 1 with c1 | c1
  ·
    have h_delta_bound_15 : S.base_valuation (ι c) ≤ 1 := by
      have := (nm c 1).2 (by rw [norm_one]; exact c1); rwa [map_one, Valuation.map_one] at this
    have h_kronecker_delta_bound : S.base_valuation 2 ≤ S.base_valuation (ι c) ^ 2 := by
      rw [← choice_alpha_exponential_bound, ← Valuation.map_pow, ← map_pow]
      refine (nm 2 (c ^ 2)).2 ?_
      rw [h2, norm_pow]
      have : ‖c‖ ^ 4 ≤ ‖c‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) c1 (by norm_num)
      have : μ ^ 4 ≤ ‖c‖ ^ 4 := pow_le_pow_left₀ m0 hc 4
      linarith
    have := weight_bound_quadratic_minus_correction S.alpha_idempotent_on_projection h_pow_le_pow_6 h_kronecker_delta_bound h_delta_bound_15 hs.constrained_kernel_image_submodule.eq hs.one hs.constrained_kernel_image_submodule.ne le (h1 _ hw c hc) (h_coeff_eq_9 _ hw c hc)
    rwa [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow, choice_alpha_exponential_bound]
  ·
    have h_depth_bound : S.base_valuation 2 ≤ 1 ^ 2 := by
      rw [one_pow, ← choice_alpha_exponential_bound]
      have := (nm 2 1).2 (by rw [h2, norm_one]; norm_num)
      rwa [map_one, Valuation.map_one] at this
    have s1 : S.base_valuation (element_a2_minus_one a) ≤ 1 := (S.base_valuation.map_sub _ _).trans (max_le (le 2) S.base_valuation.map_one.le)
    have s1' : S.base_valuation (element_a0_minus_a1 a) ≤ 1 := (S.base_valuation.map_sub _ _).trans (max_le (le 0) (le 1))
    have := weight_bound_quadratic_minus_correction S.alpha_idempotent_on_projection h_pow_le_pow_6 h_depth_bound le_rfl hs.constrained_kernel_image_submodule.eq hs.one hs.constrained_kernel_image_submodule.ne le s1 s1'
    refine this.trans ?_
    rw [one_pow, mul_one, map_mul, Valuation.map_mul, choice_alpha_exponential_bound]
    refine le_mul_of_one_le_right' ?_
    rw [map_pow, Valuation.map_pow]
    refine one_le_pow_of_one_le' ?_ 2
    have := (nm 1 c).2 (by rw [norm_one]; exact c1.le)
    rwa [map_one, Valuation.map_one] at this
end star

section fiber_product_construction
open bounded_height_framework.valuation_derivation_core bounded_height_framework.valuation_derivation_core.delta_derivative_ratios
variable {K : Type} [NormedField K] [Algebra K F]

theorem index_three_expansion (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    delta_derivative_ratios.scaled_cross_difference D δ a 3 = 4 * a 3 * (-D (a 0) * δ (a 1) * a 2 + D (a 0) * δ (a 2) * a 1 + D (a 1) * δ (a 0) * a 2 -
      D (a 1) * δ (a 2) * a 0 - D (a 2) * δ (a 0) * a 1 + D (a 2) * δ (a 1) * a 0) := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2
  show a 0 * a 1 * a 2 * a 3 * (4 * delta_derivative_ratios.common_energy_set_of_element D δ a 0 2 1 2) = _
  simp only [delta_derivative_ratios.common_energy_set_of_element, delta_derivative_ratios.pair_sup, delta_derivative_ratios.frobenius_lift_quotient_rule]
  field_simp
  ring

theorem index_one_expansion (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    delta_derivative_ratios.scaled_cross_difference D δ a 1 = -4 * a 1 * (-D (a 0) * δ (a 2) * a 3 + D (a 0) * δ (a 3) * a 2 + D (a 2) * δ (a 0) * a 3 -
      D (a 2) * δ (a 3) * a 0 - D (a 3) * δ (a 0) * a 2 + D (a 3) * δ (a 2) * a 0) := by
  have h0 := n 0; have h2 := n 2; have h3 := n 3
  show a 0 * a 1 * a 2 * a 3 * (4 * delta_derivative_ratios.common_energy_set_of_element D δ a 2 3 0 3) = _
  simp only [delta_derivative_ratios.common_energy_set_of_element, delta_derivative_ratios.pair_sup, delta_derivative_ratios.frobenius_lift_quotient_rule]
  field_simp
  ring

theorem expansion_derivation_approximation_bounds (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    delta_derivative_ratios.specific_cross_term δ a = 4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2; have h3 := n 3
  simp only [delta_derivative_ratios.specific_cross_term, delta_derivative_ratios.pair_sup]
  field_simp

theorem wronskian_identity {D : Derivation K F F} {a : Fin 4 → F} (hs : valuation_family_main_theorem.sub_equiv_inductive D a) (δ : F → F) :
    delta_derivative_ratios.specific_cross_term δ a * pairwise_wronskian D a 2 0 = a 1 ^ 7 * delta_derivative_ratios.scaled_cross_difference D δ a 3 / a 3 - a 3 ^ 7 * delta_derivative_ratios.scaled_cross_difference D δ a 1 / a 1 := by
  have n := hs.ne
  have h1 := n 1; have h3 := n 3
  by_cases c2 : (2 : F) = 0
  · have four_element_fin_vector : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, c2, mul_zero]
    rw [index_three_expansion D δ n, index_one_expansion D δ    n, expansion_derivation_approximation_bounds δ n, four_element_fin_vector]; simp
  have derivative_of_power_sum_identity := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one] at derivative_of_power_sum_identity
  have secondary_classification_result : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero c2 c2) c2
  have S : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ secondary_classification_result; linear_combination derivative_of_power_sum_identity
  rw [div_sub_div _ _ h3 h1, eq_div_iff (mul_ne_zero h3 h1), index_three_expansion D δ n, index_one_expansion D δ n, expansion_derivation_approximation_bounds δ n, pairwise_wronskian]
  linear_combination (4 * a 1 * a 3 * (D (a 0) * δ (a 2) - D (a 2) * δ (a 0))) * hs.eq +
    (4 * a 1 * a 3 * (δ (a 0) * a 2 - δ (a 2) * a 0)) * S
end fiber_product_construction

section product_of_dets_over_lambda
open bounded_height_framework.valuation_derivation_core bounded_height_framework.valuation_derivation_core.delta_derivative_ratios
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F

theorem general_index_formula (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) (i : Fin 4) :
    delta_derivative_ratios.scaled_cross_difference D δ a i = 4 * a i * ![
      δ (a 1) * pairwise_wronskian D a 2 3 + δ (a 2) * pairwise_wronskian D a 3 1 + δ (a 3) * pairwise_wronskian D a 1 2,
      δ (a 0) * pairwise_wronskian D a 2 3 + δ (a 2) * pairwise_wronskian D a 3 0 + δ (a 3) * pairwise_wronskian D a 0 2,
      δ (a 0) * pairwise_wronskian D a 3 1 + δ (a 1) * pairwise_wronskian D a 0 3 + δ (a 3) * pairwise_wronskian D a 1 0,
      δ (a 0) * pairwise_wronskian D a 2 1 + δ (a 1) * pairwise_wronskian D a 0 2 + δ (a 2) * pairwise_wronskian D a 1 0] i := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2; have h3 := n 3
  fin_cases i
  · show a 0 * a 1 * a 2 * a 3 * (4 * delta_derivative_ratios.common_energy_set_of_element D δ a 2 3 1 3) = _
    simp only [delta_derivative_ratios.common_energy_set_of_element, delta_derivative_ratios.pair_sup, delta_derivative_ratios.frobenius_lift_quotient_rule, pairwise_wronskian]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * delta_derivative_ratios.common_energy_set_of_element D δ a 2 3 0 3) = _
    simp only [delta_derivative_ratios.common_energy_set_of_element, delta_derivative_ratios.pair_sup, delta_derivative_ratios.frobenius_lift_quotient_rule, pairwise_wronskian]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * delta_derivative_ratios.common_energy_set_of_element D δ a 0 1 1 3) = _
    simp only [delta_derivative_ratios.common_energy_set_of_element, delta_derivative_ratios.pair_sup, delta_derivative_ratios.frobenius_lift_quotient_rule, pairwise_wronskian]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * delta_derivative_ratios.common_energy_set_of_element D δ a 0 2 1 2) = _
    simp only [delta_derivative_ratios.common_energy_set_of_element, delta_derivative_ratios.pair_sup, delta_derivative_ratios.frobenius_lift_quotient_rule, pairwise_wronskian]; field_simp; simp; ring

theorem weight_bound_trilinear_product {x e1 e2 ratio_bilinear_derivation_difference p1 p2 two_pow_le_ack_three : F} {r s : Γ} (hx : w x ≤ 1) (h1 : w e1 ≤ r) (h2 : w e2 ≤ r) (h3 : w ratio_bilinear_derivation_difference ≤ r)
    (q_bracket_bound : w p1 ≤ s) (pm_identity : w p2 ≤ s) (ev_negation_identity : w two_pow_le_ack_three ≤ s) :
    w (4 * x * (e1 * p1 + e2 * p2 + ratio_bilinear_derivation_difference * two_pow_le_ack_three)) ≤ w 4 * (r * s) := by
  have t : ∀ {e p : F}, w e ≤ r → w p ≤ s → w (e * p) ≤ r * s := fun he hp => by
    rw [w.map_mul]; exact mul_le_mul' he hp
  rw [w.map_mul, w.map_mul]
  refine mul_le_mul' (mul_le_of_le_one_right' hx) ?_
  exact (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (t h1 q_bracket_bound) (t h2 pm_identity))) (t h3 ev_negation_identity))

theorem singletons_iInf {D : Derivation K F F} {a : Fin 4 → F} (eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (c2 : (2 : F) ≠ 0) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have derivative_of_power_sum_identity := congrArg D eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one] at derivative_of_power_sum_identity
  have secondary_classification_result : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero c2 c2) c2
  apply mul_left_cancel₀ secondary_classification_result; linear_combination derivative_of_power_sum_identity

variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem valuation_a_i_le_one (S : complex_structure_derivation_valuation_complex 2 K F D) (hw : S.base_valuation ∈ height_bound_system K (a 1)) (hs : mirror_pair_structure D a la) (i : Fin 4) :
    S.base_valuation (a i) ≤ 1 := by
  have := (hs.le i i).1 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this

theorem wronskian_symmetry_relation (hs : mirror_pair_structure D a la) (i j : Fin 4) : pairwise_wronskian D a i j = ι la * matrix_entry_ratio D a la j i := by
  have : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  rw [matrix_entry_ratio]; field_simp

theorem valuation_wronskian_bound_derivation_approximation_bounds (S : complex_structure_derivation_valuation_complex 2 K F D) (hw : S.base_valuation ∈ height_bound_system K (a 1)) (hs : mirror_pair_structure D a la) (i j : Fin 4) :
    S.base_valuation (pairwise_wronskian D a i j) ≤ S.base_valuation (ι la) := by
  rw [wronskian_symmetry_relation hs, S.base_valuation.map_mul]
  refine mul_le_of_le_one_right' ?_
  have := (hs.le j i).2 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this

theorem valuation_difference_bound_derivation_approximation_bounds_2 (S : complex_structure_derivation_valuation_complex 2 K F D) (hw : S.base_valuation ∈ height_bound_system K (a 1)) (hs : mirror_pair_structure D a la) (d : S.Dir) :
    S.base_valuation (delta_derivative_ratios.specific_cross_term (S.δ d) a - delta_derivative_ratios.specific_cross_term S.δ0 a) ≤ S.base_valuation (ι 8) := by
  have n := hs.constrained_kernel_image_submodule.ne
  rw [expansion_derivation_approximation_bounds _ n, expansion_derivation_approximation_bounds _ n, map_ofNat]
  by_cases c2 : (2 : F) = 0
  · have four_element_fin_vector : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, c2, mul_zero]
    rw [four_element_fin_vector]; simp
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have ideal_power_estimates := singletons_iInf (D := D) hs.constrained_kernel_image_submodule.eq c2
  set E : Fin 4 → F := fun k => S.δ d (a k) - S.δ0 (a k) - φ * D (a k)
  have e : 4 * (a 0 ^ 7 * S.δ d (a 0) + a 3 ^ 7 * S.δ d (a 3) - a 1 ^ 7 * S.δ d (a 1) - a 2 ^ 7 * S.δ d (a 2)) -
      4 * (a 0 ^ 7 * S.δ0 (a 0) + a 3 ^ 7 * S.δ0 (a 3) - a 1 ^ 7 * S.δ0 (a 1) - a 2 ^ 7 * S.δ0 (a 2)) =
      4 * (a 0 ^ 7 * E 0 + a 3 ^ 7 * E 3 - a 1 ^ 7 * E 1 - a 2 ^ 7 * E 2) := by
    simp only [E]; linear_combination (4 * φ) * ideal_power_estimates
  rw [e]
  have le := valuation_a_i_le_one S hw hs
  have t : ∀ k, S.base_valuation (a k ^ 7 * E k) ≤ S.base_valuation 2 := fun k => by
    rw [S.base_valuation.map_mul, Valuation.map_pow]
    calc S.base_valuation (a k) ^ 7 * S.base_valuation (E k) ≤ 1 * S.base_valuation 2 :=
          mul_le_mul' (pow_le_one' (le k) 7) ((hφ _).trans (mul_le_of_le_one_right' (le k)))
      _ = S.base_valuation 2 := one_mul _
  rw [show (8 : F) = 4 * 2 by norm_num, S.base_valuation.map_mul, S.base_valuation.map_mul]
  refine mul_le_mul_right ?_ _
  exact (S.base_valuation.map_sub _ _).trans (max_le ((S.base_valuation.map_sub _ _).trans (max_le ((S.base_valuation.map_add _ _).trans
    (max_le (t 0) (t 3))) (t 1))) (t 2))

theorem valuation_difference_bound_derivation_approximation_bounds (S : complex_structure_derivation_valuation_complex 2 K F D) (hw : S.base_valuation ∈ height_bound_system K (a 1)) (hs : mirror_pair_structure D a la) (d : S.Dir) (i : Fin 4) :
    S.base_valuation (delta_derivative_ratios.scaled_cross_difference D (S.δ d) a i - delta_derivative_ratios.scaled_cross_difference D S.δ0 a i) ≤ S.base_valuation (ι (8 * la)) := by
  have n := hs.constrained_kernel_image_submodule.ne
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have le := valuation_a_i_le_one S hw hs
  have hE : ∀ k, S.base_valuation (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.base_valuation 2 := fun k =>
    (hφ _).trans (mul_le_of_le_one_right' (le k))
  have P := valuation_wronskian_bound_derivation_approximation_bounds S hw hs
  rw [general_index_formula D _ n, general_index_formula D _ n, map_mul, map_ofNat, show (8 : F) = 4 * 2 by norm_num, S.base_valuation.map_mul,
    S.base_valuation.map_mul]
  fin_cases i
  · have e : 4 * a 0 * (S.δ d (a 1) * pairwise_wronskian D a 2 3 + S.δ d (a 2) * pairwise_wronskian D a 3 1 + S.δ d (a 3) * pairwise_wronskian D a 1 2) -
        4 * a 0 * (S.δ0 (a 1) * pairwise_wronskian D a 2 3 + S.δ0 (a 2) * pairwise_wronskian D a 3 1 + S.δ0 (a 3) * pairwise_wronskian D a 1 2) =
        4 * a 0 * ((S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * pairwise_wronskian D a 2 3 +
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * pairwise_wronskian D a 3 1 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * pairwise_wronskian D a 1 2) := by
      simp only [pairwise_wronskian]; ring
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; rw [e]
    exact (weight_bound_trilinear_product (le 0) (hE 1) (hE 2) (hE 3) (P 2 3) (P 3 1) (P 1 2)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 1 * (S.δ d (a 0) * pairwise_wronskian D a 2 3 + S.δ d (a 2) * pairwise_wronskian D a 3 0 + S.δ d (a 3) * pairwise_wronskian D a 0 2) -
        4 * a 1 * (S.δ0 (a 0) * pairwise_wronskian D a 2 3 + S.δ0 (a 2) * pairwise_wronskian D a 3 0 + S.δ0 (a 3) * pairwise_wronskian D a 0 2) =
        4 * a 1 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * pairwise_wronskian D a 2 3 +
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * pairwise_wronskian D a 3 0 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * pairwise_wronskian D a 0 2) := by
      simp only [pairwise_wronskian]; ring
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]; rw [e]
    exact (weight_bound_trilinear_product (le 1) (hE 0) (hE 2) (hE 3) (P 2 3) (P 3 0) (P 0 2)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 2 * (S.δ d (a 0) * pairwise_wronskian D a 3 1 + S.δ d (a 1) * pairwise_wronskian D a 0 3 + S.δ d (a 3) * pairwise_wronskian D a 1 0) -
        4 * a 2 * (S.δ0 (a 0) * pairwise_wronskian D a 3 1 + S.δ0 (a 1) * pairwise_wronskian D a 0 3 + S.δ0 (a 3) * pairwise_wronskian D a 1 0) =
        4 * a 2 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * pairwise_wronskian D a 3 1 +
          (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * pairwise_wronskian D a 0 3 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * pairwise_wronskian D a 1 0) := by
      simp only [pairwise_wronskian]; ring
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; rw [e]
    exact (weight_bound_trilinear_product (le 2) (hE 0) (hE 1) (hE 3) (P 3 1) (P 0 3) (P 1 0)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 3 * (S.δ d (a 0) * pairwise_wronskian D a 2 1 + S.δ d (a 1) * pairwise_wronskian D a 0 2 + S.δ d (a 2) * pairwise_wronskian D a 1 0) -
        4 * a 3 * (S.δ0 (a 0) * pairwise_wronskian D a 2 1 + S.δ0 (a 1) * pairwise_wronskian D a 0 2 + S.δ0 (a 2) * pairwise_wronskian D a 1 0) =
        4 * a 3 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * pairwise_wronskian D a 2 1 +
          (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * pairwise_wronskian D a 0 2 + (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * pairwise_wronskian D a 1 0) := by
      simp only [pairwise_wronskian]; ring
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; rw [e]
    exact (weight_bound_trilinear_product (le 3) (hE 0) (hE 1) (hE 2) (P 2 1) (P 0 2) (P 1 0)).trans (le_of_eq (mul_assoc _ _ _).symm)
end product_of_dets_over_lambda

section ring
open bounded_height_framework.valuation_derivation_core bounded_height_framework.valuation_derivation_core.delta_derivative_ratios bounded_height_framework.valuation_derivation_framework
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem subalgebra_closure (R : Subalgebra K F) (δ : F → F) (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R)
    (ha : ∀ i, a i ∈ R ∧ (a i)⁻¹ ∈ R) (i : Fin 4) : delta_derivative_ratios.scaled_cross_difference D δ a i ∈ R ∧ delta_derivative_ratios.specific_cross_term δ a ∈ R := by
  have hep : ∀ i, delta_derivative_ratios.pair_sup δ a i ∈ R := fun i => by
    rw [delta_derivative_ratios.pair_sup, div_eq_mul_inv]; exact R.mul_mem (hR _ (ha i).1).2 (ha i).2
  have hdl : ∀ i, delta_derivative_ratios.frobenius_lift_quotient_rule D a i ∈ R := fun i => by
    rw [delta_derivative_ratios.frobenius_lift_quotient_rule, div_eq_mul_inv]; exact R.mul_mem (hR _ (ha i).1).1 (ha i).2
  have hb : ∀ i j k l, delta_derivative_ratios.common_energy_set_of_element D δ a i j k l ∈ R := fun i j k l =>
    R.sub_mem (R.mul_mem (R.sub_mem (hep i) (hep j)) (R.sub_mem (hdl k) (hdl l)))
      (R.mul_mem (R.sub_mem (hep k) (hep l)) (R.sub_mem (hdl i) (hdl j)))
  have h4 : (4 : F) ∈ R := by have := R.algebraMap_mem (4 : K); rwa [map_ofNat] at this
  have hX : a 0 * a 1 * a 2 * a 3 ∈ R :=
    R.mul_mem (R.mul_mem (R.mul_mem (ha 0).1 (ha 1).1) (ha 2).1) (ha 3).1
  refine ⟨R.mul_mem hX (R.mul_mem h4 ?_), ?_⟩
  · fin_cases i
    · exact hb 2 3 1 3
    · exact hb 2 3 0 3
    · exact hb 0 1 1 3
    · exact hb 0 2 1 2
  · have t : ∀ k, a k ^ 8 * delta_derivative_ratios.pair_sup δ a k ∈ R := fun k => R.mul_mem (R.pow_mem (ha k).1 8) (hep k)
    exact R.mul_mem h4 (R.sub_mem (R.sub_mem (R.add_mem (t 0) (t 3)) (t 1)) (t 2))

theorem a_i_in_sphere_radius_one (h : mirror_pair_structure D a la) (i : Fin 4) : a i ∈ bounded_by_power_set K (a 1) 1 := fun u hu => by
  have := h.def_ultrafilter_limit_independence u hu 3 1 (by decide)
  rw [h.one, Valuation.map_one] at this
  rw [pow_one, this]; exact Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ i)

theorem w_ij_in_sphere_radius_two (h : mirror_pair_structure D a la) (i j : Fin 4) : matrix_entry_ratio D a la i j ∈ bounded_by_power_set K (a 1) 2 := bounded_by_power_set.log_level_div (fun u hu => by
  obtain ⟨m, m0, hm⟩ : ∃ m, m ≠ 0 ∧ u m = max 1 (u (a 1)) := by
    rcases le_total (u (a 1)) 1 with b | b
    · exact ⟨1, one_ne_zero, by simp [max_eq_left b]⟩
    · exact ⟨a 1, h.constrained_kernel_image_submodule.ne 1, (max_eq_right b).symm⟩
  have b : ∀ i, u (a i / m) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (u.ne_zero_iff.2 m0)), hm]; simpa using a_i_in_sphere_radius_one h i u hu
  have e : pairwise_wronskian D a j i = m ^ 2 * (a j / m * D (a i / m) - a i / m * D (a j / m)) := by
    obtain ⟨f, hf⟩ : ∃ f, a i = m * f := ⟨a i / m, by field_simp⟩
    obtain ⟨g, hg⟩ : ∃ g, a j = m * g := ⟨a j / m, by field_simp⟩
    rw [pairwise_wronskian, hf, hg, mul_div_cancel_left₀ _ m0, mul_div_cancel_left₀ _ m0]
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  rw [e, map_mul, map_pow, hm]
  refine mul_le_of_le_one_right' (u.map_sub_le ?_ ?_) <;> rw [map_mul] <;>
    exact mul_le_one' (b _) (h.flow.reg u hu _ (b _))) la

theorem valuation_bound_on (hs : mirror_pair_structure D a la) (δ : F → F) (u : Valuation F Γ) (hu : theory_with_continuous_lub K u) (hδ : ∀ g, u (δ g) ≤ u g) :
    u (delta_derivative_ratios.scaled_cross_difference D δ a 3) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 ∧
      u (delta_derivative_ratios.scaled_cross_difference D δ a 1 / a 1) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 := by
  have n := hs.constrained_kernel_image_submodule.ne
  have twisted_action_on_triple : ∀ k, u (a k) ≤ max 1 (u (a 1)) := fun k => by simpa using a_i_in_sphere_radius_one hs k u hu
  have cross_term_difference_bound : ∀ k, u (δ (a k)) ≤ max 1 (u (a 1)) := fun k => (hδ _).trans (twisted_action_on_triple k)
  have up : ∀ i j, u (pairwise_wronskian D a i j) ≤ u (ι la) * max 1 (u (a 1)) ^ 2 := fun i j => by
    rw [wronskian_symmetry_relation hs, u.map_mul]; exact mul_le_mul_right (w_ij_in_sphere_radius_two hs j i u hu) _
  have u4 : u 4 ≤ 1 := by
    have := bounded_by_power_set.c (K := K) (t := a 1) (4 : K) u hu; rwa [map_ofNat, pow_zero] at this
  have fin : u 4 * (max 1 (u (a 1)) * (u (ι la) * max 1 (u (a 1)) ^ 2)) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 := by
    refine (mul_le_of_le_one_left' u4).trans (le_of_eq ?_)
    rw [mul_left_comm, ← pow_succ']
  constructor
  · have implication_chain_2 : delta_derivative_ratios.scaled_cross_difference D δ a 3 = 4 * a 3 * (δ (a 0) * pairwise_wronskian D a 2 1 + δ (a 1) * pairwise_wronskian D a 0 2 + δ (a 2) * pairwise_wronskian D a 1 0) :=
      general_index_formula D δ n 3
    rw [implication_chain_2]
    refine (weight_bound_trilinear_product (by rw [hs.one, u.map_one]) (cross_term_difference_bound 0) (cross_term_difference_bound 1) (cross_term_difference_bound 2) (up 2 1) (up 0 2) (up 1 0)).trans fin
  · have m1 : delta_derivative_ratios.scaled_cross_difference D δ a 1 = 4 * a 1 * (δ (a 0) * pairwise_wronskian D a 2 3 + δ (a 2) * pairwise_wronskian D a 3 0 + δ (a 3) * pairwise_wronskian D a 0 2) :=
      general_index_formula D δ n 1
    have e : delta_derivative_ratios.scaled_cross_difference D δ a 1 / a 1 = 4 * 1 * (δ (a 0) * pairwise_wronskian D a 2 3 + δ (a 2) * pairwise_wronskian D a 3 0 + δ (a 3) * pairwise_wronskian D a 0 2) := by
      rw [m1, eq_comm, eq_div_iff (n 1)]; ring
    rw [e]
    exact (weight_bound_trilinear_product u.map_one.le (cross_term_difference_bound 0) (cross_term_difference_bound 2) (cross_term_difference_bound 3) (up 2 3) (up 3 0) (up 0 2)).trans fin
end ring

section lastc
open bounded_height_framework.valuation_derivation_core bounded_height_framework.valuation_derivation_core.delta_derivative_ratios
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem norm_order_implies_valuation_order {w : Valuation F Γ} (nm : valuation_respects_norm K w) {c c' : K} (h : ‖c‖ < ‖c'‖) : w (ι c) < w (ι c') :=
  (lt_iff_lt_of_le_iff_le (nm c' c)).2 h

theorem geometric_bound_upper [IsAlgClosed K] (S : complex_structure_derivation_valuation_complex 2 K F D) (hw : S.base_valuation ∈ height_bound_system K (a 1)) (h2 : ‖(2 : K)‖ = 1 / 2)
    {μ : ℝ} (m0 : 0 ≤ μ) {g : F} (hg : Le K (a 1) g μ) : ∃ c : K, S.base_valuation g ≤ S.base_valuation (ι c) ∧ ‖c‖ ≤ μ := by
  obtain ⟨c, hc⟩ := S.scale g
  refine ⟨c, hc.le, ?_⟩
  by_contra b
  rw [not_le] at b
  have c0 : 0 < ‖c‖ := m0.trans_lt b
  obtain ⟨u, u1, primrec_snd_unpair⟩ := exists_element_with_norm_in_interval h2 ((div_lt_one c0).2 b)
  have := hg _ hw (u * c) (by rw [norm_mul]; exact (div_le_iff₀ c0).1 u1)
  rw [hc] at this
  have := (hw.1 _ _).1 this
  rw [norm_mul] at this
  nlinarith [norm_nonneg u]

theorem matrix_selector (c1 c2 : K) : ∃ c : K, ‖c1‖ ≤ ‖c‖ ∧ ‖c2‖ ≤ ‖c‖ ∧ (c = c1 ∨ c = c2) := by
  rcases le_total ‖c1‖ ‖c2‖ with h | h
  · exact ⟨c2, h, le_rfl, Or.inr rfl⟩
  · exact ⟨c1, le_rfl, h, Or.inl rfl⟩

theorem last_active_index [IsAlgClosed K] (S : complex_structure_derivation_valuation_complex 2 K F D) (hw : S.base_valuation ∈ height_bound_system K (a 1)) (hs : mirror_pair_structure D a la)
    (h2 : ‖(2 : K)‖ = 1 / 2) {μ : ℝ} (hμ : pair_lift_map (1 / 4) ≤ μ) (hμ1 : μ ≤ 1) (h1 : Le K (a 1) (element_a2_minus_one a) μ)
    (h_coeff_eq_9 : Le K (a 1) (element_a0_minus_a1 a) μ) {κ π : K} (hκ : ‖2 * κ‖ * μ ^ 2 < ‖π‖) (hπ : π ≠ 0) (residual_vector parameter_y_at_least_one : F) :
    S.base_valuation ((ι κ * quartic_expression a ^ 2 * matrix_entry_ratio D a la 0 2 / 2 - a 1 ^ 7 * residual_vector - parameter_y_at_least_one) / ι π -
      a 1 ^ 7 * ((ι κ * delta_derivative_ratios.scaled_cross_difference D S.δ0 a 3 / ι la - residual_vector) / ι π) -
      (-(ι κ * delta_derivative_ratios.scaled_cross_difference D S.δ0 a 1) / (a 1 * ι la) - parameter_y_at_least_one) / ι π) < 1 := by
  have nm := hw.1
  have n := hs.constrained_kernel_image_submodule.ne
  have hla : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  have hpi : ι π ≠ 0 := (map_ne_zero _).2 hπ
  have m0 : 0 ≤ μ := (neg_power_of_two_positive _).le.trans hμ
  have fiber_product_construction := wronskian_identity hs.constrained_kernel_image_submodule S.δ0
  have place_product_eq : delta_derivative_ratios.specific_cross_term S.δ0 a * matrix_entry_ratio D a la 0 2 =
      a 1 ^ 7 * delta_derivative_ratios.scaled_cross_difference D S.δ0 a 3 / ι la - delta_derivative_ratios.scaled_cross_difference D S.δ0 a 1 / (a 1 * ι la) := by
    calc delta_derivative_ratios.specific_cross_term S.δ0 a * matrix_entry_ratio D a la 0 2 = delta_derivative_ratios.specific_cross_term S.δ0 a * pairwise_wronskian D a 2 0 / ι la := by rw [matrix_entry_ratio, mul_div_assoc]
      _ = (a 1 ^ 7 * delta_derivative_ratios.scaled_cross_difference D S.δ0 a 3 / a 3 - a 3 ^ 7 * delta_derivative_ratios.scaled_cross_difference D S.δ0 a 1 / a 1)           / ι la := by rw [fiber_product_construction]
      _ = _ := by rw [hs.one]; ring
  have e : (ι κ * quartic_expression a ^ 2 * matrix_entry_ratio D a la 0 2 / 2 - a 1 ^ 7 * residual_vector - parameter_y_at_least_one) / ι π -
      a 1 ^ 7 * ((ι κ * delta_derivative_ratios.scaled_cross_difference D S.δ0 a 3 / ι la - residual_vector) / ι π) -
      (-(ι κ * delta_derivative_ratios.scaled_cross_difference D S.δ0 a 1) / (a 1 * ι la) - parameter_y_at_least_one) / ι π =
      ι κ * matrix_entry_ratio D a la 0 2 * (quartic_expression a ^ 2 / 2 - delta_derivative_ratios.specific_cross_term S.δ0 a) / ι π := by
    linear_combination (ι κ / ι π) * place_product_eq
  rw [e]
  obtain ⟨c1, s1, n1⟩ := geometric_bound_upper S hw h2 m0 h1
  obtain ⟨c2, s2, norm_of_two_eq_half⟩ := geometric_bound_upper S hw h2 m0 h_coeff_eq_9
  obtain ⟨matrix_divisibility_implies_subspace_preservation, hc3⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (by norm_num : 0 < 4)
  have degree_triple : ‖matrix_divisibility_implies_subspace_preservation‖ ^ 4 = 1 / 2 := by rw [← norm_pow, hc3, h2]
  obtain ⟨four_element_fin_vector, l1, height_2_decomposition, K_Co_le⟩ := matrix_selector c1 c2
  obtain ⟨c, height_2_forces_zero, decompose_height4_element, o⟩ := matrix_selector four_element_fin_vector matrix_divisibility_implies_subspace_preservation
  have h_homogeneous_dynamics : ‖c‖ ≤ μ := by
    rcases o with rfl | rfl
    · rcases K_Co_le with rfl | rfl <;> assumption
    · have : pair_lift_map (1 / 4) = ‖c‖ := by
        refine (pow_left_inj₀ (neg_power_of_two_positive _).le (norm_nonneg _) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
        rw [real_power_identity _ 4 1 (by norm_num), degree_triple, pow_one]
      exact this ▸ hμ
  have h_card_bound_7 : ‖c‖ ≤ 1 := h_homogeneous_dynamics.trans hμ1
  have period_matrix_col0 : S.base_valuation (ι c) ≤ 1 := by
    have := (nm c 1).2 (by rw [norm_one]; exact h_card_bound_7); rwa [map_one, Valuation.map_one] at this
  have choice_alpha_exponential_bound : ι 2 = (2 : F) := map_ofNat ι 2
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
    rw [← choice_alpha_exponential_bound]; exact (map_ne_zero ι).2 (fun h => by rw [h, norm_zero] at h2; norm_num at h2)
  have h_kronecker_delta_bound : S.base_valuation 2 ≤ S.base_valuation (ι c) ^ 2 := by
    rw [← choice_alpha_exponential_bound, ← Valuation.map_pow, ← map_pow]
    refine (nm 2 (c ^ 2)).2 ?_
    rw [h2, norm_pow, ← degree_triple]
    have a1 : ‖matrix_divisibility_implies_subspace_preservation‖ ^ 4 ≤ ‖c‖ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) decompose_height4_element 4
    have a2 : ‖c‖ ^ 4 ≤ ‖c‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) h_card_bound_7 (by norm_num)
    linarith
  have property_B_monotone_in_R : S.base_valuation (element_a2_minus_one a) ≤ S.base_valuation (ι c) := s1.trans ((nm _ _).2 (l1.trans height_2_forces_zero))
  have valuation_sub_le_valuation_derivation_core : S.base_valuation (element_a0_minus_a1 a) ≤ S.base_valuation (ι c) := s2.trans ((nm _ _).2 (height_2_decomposition.trans height_2_forces_zero))
  have H := weight_bound_quadratic_minus_correction S.alpha_idempotent_on_projection h_pow_le_pow_6 h_kronecker_delta_bound period_matrix_col0 hs.constrained_kernel_image_submodule.eq hs.one n (valuation_a_i_le_one S hw hs) property_B_monotone_in_R valuation_sub_le_valuation_derivation_core
  have q_bracket_bound : S.base_valuation (matrix_entry_ratio D a la 0 2) ≤ 1 := by
    have := (hs.le 0 2).2 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this
  have lt : S.base_valuation (ι (κ * (2 * c ^ 2))) < S.base_valuation (ι π) := by
    refine norm_order_implies_valuation_order nm (lt_of_le_of_lt ?_ hκ)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, ← mul_assoc, mul_comm ‖κ‖]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h_homogeneous_dynamics 2)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((S.base_valuation.ne_zero_iff).2 hpi))]
  refine lt_of_le_of_lt ?_ lt
  rw [S.base_valuation.map_mul, S.base_valuation.map_mul, map_mul, S.base_valuation.map_mul, map_mul, map_pow, S.base_valuation.map_mul, S.base_valuation.map_pow, choice_alpha_exponential_bound]
  exact mul_le_mul' (mul_le_of_le_one_right' q_bracket_bound) H
end lastc

section h_section_3
open bounded_height_framework.valuation_derivation_core bounded_height_framework.valuation_derivation_core.delta_derivative_ratios
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem difference_of_bounded (S : complex_structure_derivation_valuation_complex 2 K F D) (hs : mirror_pair_structure D a la) (W : Γ) (hW : 1 ≤ W) (ha : ∀ i, S.base_valuation (a i) ≤ W)
    (hp : ∀ i j, S.base_valuation (matrix_entry_ratio D a la i j) ≤ W ^ 2) (d : S.Dir) :
    S.base_valuation (delta_derivative_ratios.scaled_cross_difference D (S.δ d) a 3 - delta_derivative_ratios.scaled_cross_difference D S.δ0 a 3) ≤ S.base_valuation (ι (8 * la)) * W ^ 3 ∧
      S.base_valuation (delta_derivative_ratios.scaled_cross_difference D (S.δ d) a 1 / a 1 - delta_derivative_ratios.scaled_cross_difference D S.δ0 a 1 / a 1) ≤ S.base_valuation (ι (8 * la)) * W ^ 3 := by
  have n := hs.constrained_kernel_image_submodule.ne
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hE : ∀ k, S.base_valuation (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.base_valuation 2 * W := fun k =>
    (hφ _).trans (mul_le_mul_right (ha k) _)
  have P : ∀ i j, S.base_valuation (pairwise_wronskian D a i j) ≤ S.base_valuation (ι la) * W ^ 2 := fun i j => by
    rw [wronskian_symmetry_relation hs, S.base_valuation.map_mul]; exact mul_le_mul_right (hp j i) _
  have fin : S.base_valuation 4 * (S.base_valuation 2 * W * (S.base_valuation (ι la) * W ^ 2)) = S.base_valuation (ι (8 * la)) * W ^ 3 := by
    rw [map_mul ι, map_ofNat ι 8, show (8 : F) = 4 * 2 by norm_num, S.base_valuation.map_mul, S.base_valuation.map_mul, pow_succ' W 2]
    ac_rfl
  constructor
  · have h_sigma_fst_eq : delta_derivative_ratios.scaled_cross_difference D (S.δ d) a 3 = 4 * a 3 * (S.δ d (a 0) * pairwise_wronskian D a 2 1 + S.δ d (a 1) * pairwise_wronskian D a 0 2 +
        S.δ d (a 2) * pairwise_wronskian D a 1 0) := general_index_formula D _ n 3
    have sigma_fst_eq : delta_derivative_ratios.scaled_cross_difference D S.δ0 a 3 = 4 * a 3 * (S.δ0 (a 0) * pairwise_wronskian D a 2 1 + S.δ0 (a 1) * pairwise_wronskian D a 0 2 +
        S.δ0 (a 2) * pairwise_wronskian D a 1 0) := general_index_formula D _ n 3
    have e : delta_derivative_ratios.scaled_cross_difference D (S.δ d) a 3 - delta_derivative_ratios.scaled_cross_difference D S.δ0 a 3 = 4 * a 3 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * pairwise_wronskian D a 2 1 +
        (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * pairwise_wronskian D a 0 2 + (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * pairwise_wronskian D a 1 0) := by
      rw [h_sigma_fst_eq, sigma_fst_eq]; simp only [pairwise_wronskian]; ring
    rw [e, ← fin]
    exact weight_bound_trilinear_product (by rw [hs.one, Valuation.map_one]) (hE 0) (hE 1) (hE 2) (P 2 1) (P 0 2) (P 1 0)
  · have h_equivariant_matrix : delta_derivative_ratios.scaled_cross_difference D (S.δ d) a 1 = 4 * a 1 * (S.δ d (a 0) * pairwise_wronskian D a 2 3 + S.δ d (a 2) * pairwise_wronskian D a 3 0 +
        S.δ d (a 3) * pairwise_wronskian D a 0 2) := general_index_formula D _ n 1
    have analytic_range_cont : delta_derivative_ratios.scaled_cross_difference D S.δ0 a 1 = 4 * a 1 * (S.δ0 (a 0) * pairwise_wronskian D a 2 3 + S.δ0 (a 2) * pairwise_wronskian D a 3 0 +
        S.δ0 (a 3) * pairwise_wronskian D a 0 2) := general_index_formula D _ n 1
    have e : delta_derivative_ratios.scaled_cross_difference D (S.δ d) a 1 / a 1 - delta_derivative_ratios.scaled_cross_difference D S.δ0 a 1 / a 1 = 4 * 1 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * pairwise_wronskian D a 2 3 +
        (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * pairwise_wronskian D a 3 0 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * pairwise_wronskian D a 0 2) := by
      rw [h_equivariant_matrix, analytic_range_cont, ← sub_div, div_eq_iff (n 1)]; simp only [pairwise_wronskian]; ring
    rw [e, ← fin]
    exact weight_bound_trilinear_product S.base_valuation.map_one.le (hE 0) (hE 2) (hE 3) (P 2 3) (P 3 0) (P 0 2)
end h_section_3

end bounded_height_framework.valuation_derivation_core.derivation_approximation_bounds
