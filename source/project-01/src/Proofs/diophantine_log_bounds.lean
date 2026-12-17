import Proofs.diophantine_height_bounds

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2
open NumberField
open bounded_height_framework_2.number_field_data (log_house)
open bounded_height_framework_2.E.diophantine_approximation_main_2 (count_bound_formula decay_rate_formula four_times_k sum_lo_sq_times node_scale_map log_scaled_ceil_bound)

private theorem denominator_positive_diophantine_approximation_main_9 {n k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < count_bound_formula n k := by
  unfold count_bound_formula
  have : 0 < 4 * (n + 1) * k ^ 2 := by positivity
  exact_mod_cast this

private theorem coefficient_identity_diophantine_approximation_main_9 {n k : ℕ} (hk : 1 ≤ k) (J : ℝ) :
    node_scale_map n k * (four_times_k k * J) = (1 / (count_bound_formula n k : ℝ) + decay_rate_formula k) * J := by
  have hs : (four_times_k k : ℝ) ≠ 0 := by
    unfold four_times_k
    have : 0 < 4 * k := by omega
    exact_mod_cast this.ne'
  unfold node_scale_map
  field_simp

private theorem lower_bound_log_times_expression {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (J : ℝ) :
    J / (count_bound_formula n k : ℝ) ≤ log_scaled_ceil_bound n k q J * Real.log q := by
  have hr := denominator_positive_diophantine_approximation_main_9 (n := n) hk
  have h := Nat.le_ceil (J / ((count_bound_formula n k : ℝ) * Real.log q))
  unfold log_scaled_ceil_bound
  rw [div_le_iff₀ hr]
  rw [div_le_iff₀ (mul_pos hr hL)] at h
  nlinarith

private theorem log_times_count_bound {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) {J : ℝ} (left_kernel_of_one_minus_eps : 0 < J)
    (hq : Real.log q ≤ decay_rate_formula k * J) : log_scaled_ceil_bound n k q J * Real.log q ≤ (1 / (count_bound_formula n k : ℝ) + decay_rate_formula k) * J := by
  have hr := denominator_positive_diophantine_approximation_main_9 (n := n) hk
  have h := Nat.ceil_lt_add_one (div_nonneg left_kernel_of_one_minus_eps.le (mul_pos hr hL).le)
  unfold log_scaled_ceil_bound
  have e : J / ((count_bound_formula n k : ℝ) * Real.log q) * Real.log q = 1 / (count_bound_formula n k : ℝ) * J := by
    field_simp
  nlinarith

private theorem one_is_zero_in_ring_int {F : Type} [Field F] [NumberField F] : log_house (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_pow (1 : F) 0
  simp [log_house, h]

theorem evaluation_log_inequalities_holds : evaluation_log_inequalities := by
  intro F _ _ ι n s k hn hnk Q' J z u τ q c left_kernel_of_one_minus_eps hqp hq hz
  have hk : 1 ≤ k := by omega
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hqp.one_lt)
  have hr := denominator_positive_diophantine_approximation_main_9 (n := n) hk
  have homogeneous_poly_norm_bound_variety_ideal_tools := log_times_count_bound (n := n) hk hL left_kernel_of_one_minus_eps hq
  have ideal_restriction_norm_bound := lower_bound_log_times_expression (n := n) hk hL J
  have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : (0 : ℝ) ≤ four_times_k k * J := by positivity
  have hT := coefficient_identity_diophantine_approximation_main_9 (n := n) hk J
  refine ⟨fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · show (log_scaled_ceil_bound n k q J * sum_lo_sq_times n k τ l : ℕ) * Real.log q ≤ (sum_lo_sq_times n k τ l * node_scale_map n k) * (four_times_k k * J)
    push_cast
    rw [mul_assoc (sum_lo_sq_times n k τ l : ℝ) (node_scale_map n k), hT]
    have : (0 : ℝ) ≤ sum_lo_sq_times n k τ l := Nat.cast_nonneg _
    nlinarith
  · show (Q' : ℝ) * (log_house (z l) - ((log_scaled_ceil_bound n k q J * sum_lo_sq_times n k τ l : ℕ) : ℝ) * Real.log q) ≤ four_times_k k * J
    have h_comp_cond : (count_bound_formula n k : ℝ) * τ l ≤ sum_lo_sq_times n k τ l := Nat.le_ceil _
    have h1 : τ l * J ≤ sum_lo_sq_times n k τ l * (J / (count_bound_formula n k : ℝ)) := by
      rw [mul_div_assoc']
      rw [le_div_iff₀ hr]
      nlinarith
    have h2 : (sum_lo_sq_times n k τ l : ℝ) * (J / (count_bound_formula n k : ℝ)) ≤ sum_lo_sq_times n k τ l * (log_scaled_ceil_bound n k q J * Real.log q) :=
      mul_le_mul_of_nonneg_left ideal_restriction_norm_bound (Nat.cast_nonneg _)
    have hneg : log_house (z l) - ((log_scaled_ceil_bound n k q J * sum_lo_sq_times n k τ l : ℕ) : ℝ) * Real.log q ≤ 0 := by
      push_cast
      nlinarith [(hz l).1]
    have : (Q' : ℝ) * (log_house (z l) - ((log_scaled_ceil_bound n k q J * sum_lo_sq_times n k τ l : ℕ) : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
    linarith
  · show (log_scaled_ceil_bound n k q J : ℝ) * Real.log q ≤ node_scale_map n k * (four_times_k k * J)
    rw [hT]
    exact homogeneous_poly_norm_bound_variety_ideal_tools
  · show (Q' : ℝ) * (log_house (1 : 𝓞 F) - (log_scaled_ceil_bound n k q J : ℝ) * Real.log q) ≤ four_times_k k * J
    rw [one_is_zero_in_ring_int]
    have : 0 ≤ (log_scaled_ceil_bound n k q J : ℝ) * Real.log q := by positivity
    have : (Q' : ℝ) * (0 - (log_scaled_ceil_bound n k q J : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2
