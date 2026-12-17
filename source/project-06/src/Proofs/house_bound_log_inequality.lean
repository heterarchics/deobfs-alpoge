import Proofs.diophantine_height_bounds_2

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
open MvPolynomial NumberField
open bounded_height_framework.height_bound_monomial_system (log_house)
open bounded_height_framework.E.diophantine_approximation_main_4 (nonzero_label decay_rate_formula sum_lo_sq_times four_times_k node_scale_map weight_vector_witt_vector_weight_filtration log_scaled_ceil_bound count_bound_formula max_poly_weight)

private lemma house_bound_by_power (hH : house_bound_and_subadditive_height) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ finsupp_from_fin_function q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (finsupp_from_fin_function q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have h0 : ⌊house (x : F)⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  unfold finsupp_from_fin_function
  refine ⟨?_, ?_⟩
  · calc (q : ℝ) ^ Nat.log q ⌊house (x : F)⌋₊ = ((q ^ Nat.log q ⌊house (x : F)⌋₊ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self q h0
      _ ≤ house (x : F) := Nat.floor_le (by linarith)
  · calc house (x : F) < (⌊house (x : F)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((q ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hq.one_lt _)
      _ = (q : ℝ) ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) := by push_cast; rfl

private lemma log_of_power_in_ring_of_integers (hH : house_bound_and_subadditive_height) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    log_house ((q : 𝓞 F) ^ i) = i * Real.log q := by
  obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ i) 0).2.2.1
  have hc : (((q : 𝓞 F) ^ i : 𝓞 F) : F) = ((q ^ i : ℕ) : F) := by push_cast; rfl
  have hh : house (((q : 𝓞 F) ^ i : 𝓞 F) : F) = (q : ℝ) ^ i := by
    rw [hw, hc, InfinitePlace.map_natCast]; push_cast; rfl
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  rw [log_house, hh, max_eq_right h1, Real.log_pow]

private lemma weight_of_variable {ι : Type} (w : ι → ℕ) (l : ι) : max_poly_weight w (X l : MvPolynomial ι ℤ) = w l := by
  simp [max_poly_weight, MvPolynomial.support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem main_result_case_a_zero_one_inequalities : case_a_zero_one_inequalities := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c left_kernel_of_one_minus_eps hq hη hQ hz hu j a ha
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs : (0 : ℝ) < four_times_k k := by simp only [four_times_k]; push_cast; linarith
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  obtain ⟨hlo, hhi⟩ := house_bound_by_power hH hq (hu j)
  have h1 : 1 ≤ house (z (u j) : F) := (hH F (z (u j)) (z (u j))).1 (hu j)
  have h_log_house_eq_4 : log_house (z (u j)) = Real.log (house (z (u j) : F)) := by rw [log_house, max_eq_right h1]
  have log_house_bound_3 : (finsupp_from_fin_function q (z (u j)) : ℝ) * Real.log q ≤ log_house (z (u j)) := by
    rw [h_log_house_eq_4, ← Real.log_pow]; exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) hlo
  have hlt : log_house (z (u j)) - finsupp_from_fin_function q (z (u j)) * Real.log q < Real.log q := by
    rw [h_log_house_eq_4]
    have h2 := Real.log_lt_log (by linarith) hhi
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  obtain ⟨h_eval_vanishes, g_nonzero_tau, h_scaling_2⟩ := hz (u j)
  rcases ha with rfl | rfl
  · simp only [degree_bound_assignment, evaluation_with_poly_map, weight_vector_witt_vector_weight_filtration, algebraic_value_assignment, nonzero_label, mv_poly_variable_map, Matrix.cons_val_zero]
    refine ⟨?_, ?_⟩
    · have he : 1 / (4 * (four_times_k k : ℝ)) * (four_times_k k * J) = J / 4 := by field_simp
      rw [he]; nlinarith
    · calc (Q' : ℝ) * (log_house (z (u j)) - finsupp_from_fin_function q (z (u j)) * Real.log q) ≤ Q' * Real.log q :=
            mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
        _ ≤ four_times_k k * J := hQ
  · simp only [degree_bound_assignment, evaluation_with_poly_map, weight_vector_witt_vector_weight_filtration, algebraic_value_assignment, nonzero_label, mv_poly_variable_map, Matrix.cons_val_one, Matrix.cons_val_zero, weight_of_variable]
    have hR : (0 : ℝ) < count_bound_formula n k := by simp only [count_bound_formula]; push_cast; positivity
    have h_is_integral_2 : J / (count_bound_formula n k * Real.log q) ≤ log_scaled_ceil_bound n k q J := Nat.le_ceil _
    have h_ceil_lt : (log_scaled_ceil_bound n k q J : ℝ) < J / (count_bound_formula n k * Real.log q) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h_comp_cond : (count_bound_formula n k : ℝ) * τ (u j) ≤ sum_lo_sq_times n k τ (u j) := Nat.le_ceil _
    have log_height_division_bound : J / (count_bound_formula n k * Real.log q) * Real.log q = J / count_bound_formula n k := by field_simp
    refine ⟨?_, ?_⟩
    · have key : (sum_lo_sq_times n k τ (u j) : ℝ) * node_scale_map n k * (four_times_k k * J) =
          sum_lo_sq_times n k τ (u j) * (J / count_bound_formula n k + decay_rate_formula k * J) := by
        unfold node_scale_map; field_simp
      have hb : (log_scaled_ceil_bound n k q J : ℝ) * Real.log q ≤ J / count_bound_formula n k + decay_rate_formula k * J := by
        have := mul_lt_mul_of_pos_right h_ceil_lt hlq
        rw [add_mul, log_height_division_bound, one_mul] at this; linarith
      rw [key]; push_cast
      rw [mul_comm (log_scaled_ceil_bound n k q J : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    · rw [log_of_power_in_ring_of_integers hH hq.one_lt.le]
      have h_entropy_bound_8 : τ (u j) * J ≤ sum_lo_sq_times n k τ (u j) * (log_scaled_ceil_bound n k q J * Real.log q) := by
        have h3 : J / count_bound_formula n k ≤ log_scaled_ceil_bound n k q J * Real.log q := by
          rw [← log_height_division_bound]; exact mul_le_mul_of_nonneg_right h_is_integral_2 hlq.le
        have h4 : τ (u j) * J = (count_bound_formula n k * τ (u j)) * (J / count_bound_formula n k) := by field_simp
        rw [h4]
        exact mul_le_mul h_comp_cond h3 (by positivity) (Nat.cast_nonneg _)
      have hneg : (finsupp_from_fin_function q (z (u j)) : ℝ) * Real.log q - ((log_scaled_ceil_bound n k q J * sum_lo_sq_times n k τ (u j) : ℕ) : ℝ) * Real.log q ≤ 0 := by
        push_cast; nlinarith
      calc (Q' : ℝ) * ((finsupp_from_fin_function q (z (u j)) : ℝ) * Real.log q - ((log_scaled_ceil_bound n k q J * sum_lo_sq_times n k τ (u j) : ℕ) : ℝ) * Real.log q)
          ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
        _ ≤ four_times_k k * J := by positivity

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
