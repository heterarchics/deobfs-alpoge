module
public import Proofs.height_valuation_j_invariant
public import Proofs.number_field_height_bounds_3

@[expose] public section

namespace number_field_height_valuation_bounds

open NumberField IsDedekindDomain Real Module diophantine_approximation_height_bounds

variable {F : Type} [Field F] [NumberField F]

theorem number_field_height_bound_number_field_height_valuation_bounds {d : ℕ} {ε A : ℝ} (h : cone_small_valuation d ε A) (hd : finrank ℚ F = d) :
    height_bound_property_number_field_height_valuation_bounds F (1 + ε) (A * (1 + log |(discr F : ℝ)|)) :=
  fun x hx0 hx1 => h F hd x hx0 hx1

theorem height_inequality_j {κ c : ℝ} (habc : height_bound_property_number_field_height_valuation_bounds F κ c) (hκ : 0 ≤ κ) {j : F} (hj0 : j ≠ 0)
    (hj1 : j ≠ 1728) {n M : ℕ} (reduction_coordinate_height_dichotomy : 6 ∣ n) (hn : n ≠ 0) (hM : 0 < M) {η : ℝ}
    (hE : sum_abs_norms_div_degree (good_reduction_set n j) + sum_abs_norms_div_degree (bounded_valuation_set n M j) ≤ η * (ht j + 1))
    (hθ : κ * (5 / 6 + 1 / M + η) < 1) :
    ht j ≤ (κ * (log n + η + 2 * log 1728) + c + log 1728) / (1 - κ * (5 / 6 + 1 / M + η)) := by
  set x : F := j / 1728 with h_x_def
  have h_1728_ne_zero : (1728 : F) ≠ 0 := by norm_num
  have hx0 : x ≠ 0 := div_ne_zero hj0 h_1728_ne_zero
  have hx1 : x ≠ 1 := by
    intro h
    apply hj1
    rw [h_x_def, div_eq_one_iff_eq h_1728_ne_zero] at h
    exact h
  have h1 := habc x hx0 hx1
  have h2 := height_upper_bound_number_field_height_valuation_bounds hj0 hj1 reduction_coordinate_height_dichotomy hn hM
  have h3 : ht j ≤ ht x + log 1728 := by
    have := height_div_bound_valuation_height_bounds_5 j (n := 1728) (by norm_num)
    simpa using this
  have h_theta_2 : 0 < 1 - κ * (5 / 6 + 1 / M + η) := by linarith
  rw [le_div_iff₀ h_theta_2]
  nlinarith [mul_le_mul_of_nonneg_left h2 hκ, mul_le_mul_of_nonneg_left hE hκ]

noncomputable def param_n_bound (κ : ℝ) : ℕ := ⌈36 * κ / (6 - 5 * κ)⌉₊ + 1

theorem param_bound_inequality_number_field_height_valuation_bounds {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 6 / 5) :
    0 < param_n_bound κ ∧
      κ * (5 / 6 + 1 / param_n_bound κ + 2 / param_n_bound κ) ≤ 1 - (6 - 5 * κ) / 12 := by
  have hpos : 0 < 6 - 5 * κ := by linarith
  have hM : 36 * κ / (6 - 5 * κ) < (param_n_bound κ : ℝ) := by
    unfold param_n_bound
    push_cast
    linarith [Nat.le_ceil (36 * κ / (6 - 5 * κ))]
  have m_pos_x : (0 : ℝ) < param_n_bound κ :=
    lt_of_le_of_lt (div_nonneg (by linarith) hpos.le) hM
  refine ⟨by exact_mod_cast m_pos_x, ?_⟩
  have hlt : 36 * κ < param_n_bound κ * (6 - 5 * κ) := by rwa [div_lt_iff₀ hpos] at hM
  have key : 3 * κ / param_n_bound κ < (6 - 5 * κ) / 12 := by
    rw [div_lt_div_iff₀ m_pos_x (by norm_num)]
    nlinarith
  have e : κ * (5 / 6 + 1 / (param_n_bound κ : ℝ) + 2 / param_n_bound κ) =
      5 * κ / 6 + 3 * κ / param_n_bound κ := by ring
  rw [e]
  linarith

end number_field_height_valuation_bounds
