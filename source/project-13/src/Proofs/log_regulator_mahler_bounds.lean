import Proofs.diophantine_factorization_bounds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open NumberField Module
open bounded_height_framework.E.diophantine_approximation_main_5 (scaled_k_pow8 four_times_k decay_rate_formula)

namespace log_regulator_mahler_bounds

theorem log_le_linear_bound_log_regulator_mahler_bounds (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    Real.log y ≤ Real.log c + y / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h
  linarith

theorem a_log_X_bound (a X : ℝ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) : a * Real.log X ≤ X - 2 * a := by
  have ha0 : 0 < a := by linarith
  have h_log_height_nonneg_3 : 0 < X := by nlinarith
  have h1 := log_le_linear_bound_log_regulator_mahler_bounds X (2 * a) h_log_height_nonneg_3 (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * a by linarith)
  have h3 : a * (X / (2 * a)) = X / 2 := by field_simp
  calc a * Real.log X ≤ a * (Real.log (2 * a) + X / (2 * a) - 1) :=
        mul_le_mul_of_nonneg_left h1 ha0.le
    _ = a * Real.log (2 * a) + X / 2 - a := by rw [mul_sub, mul_add, h3, mul_one]
    _ ≤ a * (2 * a - 1) + X / 2 - a := by nlinarith [mul_le_mul_of_nonneg_left h2 ha0.le]
    _ ≤ X - 2 * a := by nlinarith

theorem a_log_prime_bound (a X : ℝ) (q : ℕ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) (hq : q.Prime)
    (hqX : (q : ℝ) ≤ 2 * X ^ 10) : a / 10 * Real.log q ≤ X := by
  have h_log_height_nonneg_3 : 0 < X := by nlinarith
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hl : Real.log q ≤ Real.log 2 + 10 * Real.log X := by
    calc Real.log q ≤ Real.log (2 * X ^ 10) := Real.log_le_log zero_character_bounded_denominator hqX
      _ = Real.log 2 + 10 * Real.log X := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hm := a_log_X_bound a X ha hX
  calc a / 10 * Real.log q ≤ a / 10 * (1 + 10 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ = a / 10 + a * Real.log X := by ring
    _ ≤ X := by linarith

theorem log_regulator_degree_bound (F : Type) [Field F] [NumberField F] (h0 : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F) :
    Real.log (3 + aux_diameter_fn F) ≤ 4 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp h0
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) he
  have hpos : 0 < (finrank ℚ F : ℝ) := by linarith
  have hle : 3 + aux_diameter_fn F ≤ 5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
    unfold aux_diameter_fn
    nlinarith
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    linarith
  have nonvanishing_log_representation : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  calc Real.log (3 + aux_diameter_fn F)
        ≤ Real.log (5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)) :=
        Real.log_le_log (by unfold aux_diameter_fn; positivity) hle
    _ = Real.log 5 + 2 * Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
            Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_exp]
        push_cast
        ring
    _ ≤ 4 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by linarith

end log_regulator_mahler_bounds

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open NumberField
open bounded_height_framework.height_bound_monomial_system (log_house)
open bounded_height_framework.E.diophantine_approximation_main_5 (count_bound_formula decay_rate_formula four_times_k sum_lo_sq_times node_scale_map log_scaled_ceil_bound)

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

private theorem upper_bound_log_times_expression {n k q : ℕ} (hk : 1 ≤ k) (hL : 0 < Real.log q) {J : ℝ} (left_kernel_of_one_minus_eps : 0 < J)
    (hq : Real.log q ≤ decay_rate_formula k * J) : log_scaled_ceil_bound n k q J * Real.log q ≤ (1 / (count_bound_formula n k : ℝ) + decay_rate_formula k) * J := by
  have hr := denominator_positive_diophantine_approximation_main_9 (n := n) hk
  have h := Nat.ceil_lt_add_one (div_nonneg left_kernel_of_one_minus_eps.le (mul_pos hr hL).le)
  unfold log_scaled_ceil_bound
  have e : J / ((count_bound_formula n k : ℝ) * Real.log q) * Real.log q = 1 / (count_bound_formula n k : ℝ) * J := by
    field_simp
  nlinarith

private theorem valuation_one_log_house_valuation_properties {F : Type} [Field F] [NumberField F] : log_house (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_pow (1 : F) 0
  simp [log_house, h]

theorem evaluation_log_inequalities_holds : prime_log_inequality_base := by
  intro F _ _ ι n s k hn hnk Q' J z u τ q c left_kernel_of_one_minus_eps hqp hq hz
  have hk : 1 ≤ k := by omega
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hqp.one_lt)
  have hr := denominator_positive_diophantine_approximation_main_9 (n := n) hk
  have bound_monotone_exponent := upper_bound_log_times_expression (n := n) hk hL left_kernel_of_one_minus_eps hq
  have ideal_restriction_norm_bound := lower_bound_log_times_expression (n := n) hk hL J
  have eval2_homogeneous_scaling_compatible_embedding_lifting : (0 : ℝ) ≤ four_times_k k * J := by positivity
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
    exact bound_monotone_exponent
  · show (Q' : ℝ) * (log_house (1 : 𝓞 F) - (log_scaled_ceil_bound n k q J : ℝ) * Real.log q) ≤ four_times_k k * J
    rw [valuation_one_log_house_valuation_properties]
    have : 0 ≤ (log_scaled_ceil_bound n k q J : ℝ) * Real.log q := by positivity
    have : (Q' : ℝ) * (0 - (log_scaled_ceil_bound n k q J : ℝ) * Real.log q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open MvPolynomial NumberField
open bounded_height_framework.height_bound_monomial_system (log_house)
open bounded_height_framework.E.diophantine_approximation_main_5 (nonzero_label decay_rate_formula sum_lo_sq_times four_times_k node_scale_map weight_vector_witt_vector_weight_filtration log_scaled_ceil_bound count_bound_formula max_poly_weight)

private lemma house_q_adic_bound (hH : house_bound_and_subadditive_height) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ degree_bound_polynomial_unit_cancellation q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (degree_bound_polynomial_unit_cancellation q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have h0 : ⌊house (x : F)⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  unfold degree_bound_polynomial_unit_cancellation
  refine ⟨?_, ?_⟩
  · calc (q : ℝ) ^ Nat.log q ⌊house (x : F)⌋₊ = ((q ^ Nat.log q ⌊house (x : F)⌋₊ : ℕ) : ℝ) := by
          push_cast; rfl
      _ ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self q h0
      _ ≤ house (x : F) := Nat.floor_le (by linarith)
  · calc house (x : F) < (⌊house (x : F)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((q ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hq.one_lt _)
      _ = (q : ℝ) ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) := by push_cast; rfl

private lemma log_of_q_power (hH : house_bound_and_subadditive_height) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : 1 ≤ q) (i : ℕ) :
    log_house ((q : 𝓞 F) ^ i) = i * Real.log q := by
  obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ i) 0).2.2.1
  have hc : (((q : 𝓞 F) ^ i : 𝓞 F) : F) = ((q ^ i : ℕ) : F) := by push_cast; rfl
  have hh : house (((q : 𝓞 F) ^ i : 𝓞 F) : F) = (q : ℝ) ^ i := by
    rw [hw, hc, InfinitePlace.map_natCast]; push_cast; rfl
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  rw [log_house, hh, max_eq_right h1, Real.log_pow]

private lemma weight_of_variable {ι : Type} (w : ι → ℕ) (l : ι) : max_poly_weight w (X l : MvPolynomial ι ℤ) = w l := by
  simp [max_poly_weight, MvPolynomial.support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem prime_log_inequality_cases_zero_one : prime_log_inequality_cases_01 := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c left_kernel_of_one_minus_eps hq hη hQ hz hu j a ha
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs : (0 : ℝ) < four_times_k k := by simp only [four_times_k]; push_cast; linarith
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  obtain ⟨hlo, hhi⟩ := house_q_adic_bound hH hq (hu j)
  have h1 : 1 ≤ house (z (u j) : F) := (hH F (z (u j)) (z (u j))).1 (hu j)
  have h_log_house_eq : log_house (z (u j)) = Real.log (house (z (u j) : F)) := by rw [log_house, max_eq_right h1]
  have log_house_bound : (degree_bound_polynomial_unit_cancellation q (z (u j)) : ℝ) * Real.log q ≤ log_house (z (u j)) := by
    rw [h_log_house_eq, ← Real.log_pow]; exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) hlo
  have hlt : log_house (z (u j)) - degree_bound_polynomial_unit_cancellation q (z (u j)) * Real.log q < Real.log q := by
    rw [h_log_house_eq]
    have h2 := Real.log_lt_log (by linarith) hhi
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  obtain ⟨h_eval_vanishes, g_nonzero_tau, h_scaling⟩ := hz (u j)
  rcases ha with rfl | rfl
  · simp only [degree_weight_assignment, evaluation_with_poly_map, weight_vector_witt_vector_weight_filtration, algebraic_value_assignment, nonzero_label, mv_poly_variable_map, Matrix.cons_val_zero]
    refine ⟨?_, ?_⟩
    · have he : 1 / (4 * (four_times_k k : ℝ)) * (four_times_k k * J) = J / 4 := by field_simp
      rw [he]; nlinarith
    · calc (Q' : ℝ) * (log_house (z (u j)) - degree_bound_polynomial_unit_cancellation q (z (u j)) * Real.log q) ≤ Q' * Real.log q :=
            mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
        _ ≤ four_times_k k * J := hQ
  · simp only [degree_weight_assignment, evaluation_with_poly_map, weight_vector_witt_vector_weight_filtration, algebraic_value_assignment, nonzero_label, mv_poly_variable_map, Matrix.cons_val_one,
        Matrix.cons_val_zero, weight_of_variable]
    have hR : (0 : ℝ) < count_bound_formula n k := by simp only [count_bound_formula]; push_cast; positivity
    have h_is_integral : J / (count_bound_formula n k * Real.log q) ≤ log_scaled_ceil_bound n k q J := Nat.le_ceil _
    have h_ceil_lt : (log_scaled_ceil_bound n k q J : ℝ) < J / (count_bound_formula n k * Real.log q) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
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
    · rw [log_of_q_power hH hq.one_lt.le]
      have h_entropy_bound_6 : τ (u j) * J ≤ sum_lo_sq_times n k τ (u j) * (log_scaled_ceil_bound n k q J * Real.log q) := by
        have h3 : J / count_bound_formula n k ≤ log_scaled_ceil_bound n k q J * Real.log q := by
          rw [← log_height_division_bound]; exact mul_le_mul_of_nonneg_right h_is_integral hlq.le
        have h4 : τ (u j) * J = (count_bound_formula n k * τ (u j)) * (J / count_bound_formula n k) := by field_simp
        rw [h4]
        exact mul_le_mul h_comp_cond h3 (by positivity) (Nat.cast_nonneg _)
      have hneg : (degree_bound_polynomial_unit_cancellation q (z (u j)) : ℝ) * Real.log q - ((log_scaled_ceil_bound n k q J * sum_lo_sq_times n k τ (u j) : ℕ) : ℝ) *
          Real.log q ≤ 0 := by
        push_cast; nlinarith
      calc (Q' : ℝ) * ((degree_bound_polynomial_unit_cancellation q (z (u j)) : ℝ) * Real.log
            q - ((log_scaled_ceil_bound n k q J * sum_lo_sq_times n k τ (u j) : ℕ) : ℝ) * Real.log q)
          ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
        _ ≤ four_times_k k * J := by positivity

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open bounded_height_framework.height_bound_monomial_system (log_house)
open bounded_height_framework.E.diophantine_approximation_main_5 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula decay_rate_formula sum_lo_sq_times scaled_k_pow8 four_times_k node_scale_map weight_vector_witt_vector_weight_filtration shifted_ratio variable_index_mapping log_scaled_ceil_bound)

private theorem exists_root_dominated_sequence_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ aux_diameter_fn F := by
  unfold aux_diameter_fn; positivity

private theorem house_q_adic_bound_public (hH : house_bound_and_subadditive_height) {F : Type} [Field F] [NumberField F] {q : ℕ}
    (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ degree_bound_polynomial_unit_cancellation q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (degree_bound_polynomial_unit_cancellation q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have hfl : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
  constructor
  · have h2 := Nat.pow_log_le_self q (Nat.one_le_iff_ne_zero.mp hfl)
    have h3 : ((q ^ degree_bound_polynomial_unit_cancellation q x : ℕ) : ℝ) ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast h2
    push_cast at h3
    exact h3.trans (Nat.floor_le (by linarith))
  · have h2 := Nat.lt_pow_succ_log_self hq.one_lt ⌊house (x : F)⌋₊
    have h3 : ((⌊house (x : F)⌋₊ : ℕ) : ℝ) + 1 ≤ ((q ^ (degree_bound_polynomial_unit_cancellation q x + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h3
    have h4 := Nat.lt_floor_add_one (house (x : F))
    linarith

private theorem log_house_minus_m_log_q_bound {F : Type} [Field F] [NumberField F] {y : 𝓞 F} {B : ℝ} {q m : ℕ}
    (hq : 1 ≤ q)
    (hB : 1 ≤ B) (h : house (y : F) ≤ B * (q : ℝ) ^ m) : log_house y - m * Real.log q ≤ Real.log B := by
  have hqm : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hq)
  have hmax : max 1 (house (y : F)) ≤ B * (q : ℝ) ^ m := max_le (by nlinarith) h
  have h2 := Real.log_le_log (lt_max_of_lt_left one_pos) hmax
  rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at h2
  simp only [bounded_height_framework.height_bound_monomial_system.log_house]
  linarith

private theorem h_S_h_upper_bound {Q' : ℕ} {x L J : ℝ} (hx : x ≤ L) (hL : Q' * L ≤ J) : Q' * x ≤ J :=
  (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans hL

theorem prime_log_inequality_cases_two_three : prime_log_inequality_cases_23 := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c left_kernel_of_one_minus_eps hq h_intro_3 _ h_one_le_gr hz h_u_exists_4 lin_diff_eq j a ha
  set x := z (u j)
  set i := degree_bound_polynomial_unit_cancellation q x
  have hx : x ≠ 0 := (h_u_exists_4 j).1
  have hk : (0 : ℝ) < four_times_k k := by
    have : 0 < k := lt_of_lt_of_le hn hnk
    unfold four_times_k; push_cast; positivity
  have h_log_inverse_eq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hr0 := exists_root_dominated_sequence_nonneg F
  have hB : (1 : ℝ) ≤ 3 + aux_diameter_fn F := by linarith
  obtain ⟨h_inv_ge_one, h_house_power⟩ := house_q_adic_bound_public hH hq hx
  rcases ha with rfl | rfl
  ·
    have hden : (degree_weight_assignment (s := s) n k q J τ z u (nonzero_label j () 2) : ℝ) = i + 1 := by
      show ((degree_bound_polynomial_unit_cancellation q (z (u j)) + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have h_measure_bound_2 : evaluation_with_poly_map (s := s) n k τ u (nonzero_label j () 2) * (four_times_k k * J) = (1 / 4 + decay_rate_formula k) * J := by
      show (1 / 4 + decay_rate_formula k) / (four_times_k k : ℝ) * (four_times_k k * J) = _
      field_simp
    rw [hden, h_measure_bound_2]
    constructor
    · have h1 : (i : ℝ) * Real.log q ≤ log_house x := by
        rw [← Real.log_pow]
        simp only [bounded_height_framework.height_bound_monomial_system.log_house]
        exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) (h_inv_ge_one.trans (le_max_right _ _))
      obtain ⟨hl, -, hτ⟩ := hz (u j)
      have : τ (u j) * J ≤ 1 / 4 * J := mul_le_mul_of_nonneg_right hτ left_kernel_of_one_minus_eps.le
      nlinarith
    · refine h_S_h_upper_bound ?_ h_one_le_gr
      have hnum : algebraic_value_assignment (s := s) n k q J z u c (nonzero_label j () 2) =
          (q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + i + 1) - c j * x := rfl
      rw [hnum]
      have hcast : ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine log_house_minus_m_log_q_bound hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + i + 1) - c j * x) 1).2.2.1
      rw [hw]
      calc w (((q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + i + 1) - c j * x : 𝓞 F) : F) ≤ aux_diameter_fn F * w (x : F) :=
            lin_diff_eq j w
        _ ≤ aux_diameter_fn F * house (x : F) := mul_le_mul_of_nonneg_left ((hH F x x).2.1 w) hr0
        _ ≤ aux_diameter_fn F * (q : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_left h_house_power.le hr0
        _ ≤ (3 + aux_diameter_fn F) * (q : ℝ) ^ (i + 1) := by
          have : (0 : ℝ) ≤ (q : ℝ) ^ (i + 1) := by positivity
          nlinarith
  ·
    have hden : (degree_weight_assignment (s := s) n k q J τ z u (nonzero_label j () 3) : ℝ) = log_scaled_ceil_bound n k q J + 1 := by
      show ((log_scaled_ceil_bound n k q J + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have h_measure_bound_2 : evaluation_with_poly_map (s := s) n k τ u (nonzero_label j () 3) * (four_times_k k * J) =
        (1 / (count_bound_formula n k : ℝ) + 2 * decay_rate_formula k) * J := by
      show (1 / (count_bound_formula n k : ℝ) + 2 * decay_rate_formula k) / (four_times_k k : ℝ) * (four_times_k k * J) = _
      field_simp
    rw [hden, h_measure_bound_2]
    constructor
    · have hr : (0 : ℝ) < count_bound_formula n k := by
        have : 0 < k := lt_of_lt_of_le hn hnk
        unfold count_bound_formula; push_cast; positivity
      have hc := Nat.ceil_lt_add_one (div_nonneg left_kernel_of_one_minus_eps.le (mul_pos hr h_log_inverse_eq).le)
      have h1 : (log_scaled_ceil_bound n k q J : ℝ) * Real.log q < J / count_bound_formula n k + Real.log q := by
        have h2 := mul_lt_mul_of_pos_right hc h_log_inverse_eq
        have h3 : J / ((count_bound_formula n k : ℝ) * Real.log q) * Real.log q = J / count_bound_formula n k := by
          field_simp
        unfold log_scaled_ceil_bound; nlinarith
      have h4 : J / (count_bound_formula n k : ℝ) = 1 / count_bound_formula n k * J := by ring
      nlinarith
    · refine h_S_h_upper_bound ?_ h_one_le_gr
      have hnum : algebraic_value_assignment (s := s) n k q J z u c (nonzero_label j () 3) = c j := rfl
      rw [hnum]
      have hcast : ((log_scaled_ceil_bound n k q J : ℝ) + 1) = ((log_scaled_ceil_bound n k q J + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine log_house_minus_m_log_q_bound hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F (c j) 1).2.2.1
      rw [hw, ← w.norm_embedding_eq]
      set e := w.embedding
      have hU : 0 < ‖e (x : F)‖ := by
        rw [norm_pos_iff, map_ne_zero]
        exact_mod_cast hx
      have hbx : house (x : F) ≤ 3 * ‖e (x : F)‖ := (h_u_exists_4 j).2 e
      have hsx : ‖e ((((q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + i + 1) - c j * x : 𝓞 F) : F))‖ ≤
          aux_diameter_fn F * ‖e (x : F)‖ := by
        rw [w.norm_embedding_eq, w.norm_embedding_eq]; exact lin_diff_eq j w
      have fiber_product_construction : e ((c j : 𝓞 F) : F) * e (x : F) =
          (q : ℂ) ^ (log_scaled_ceil_bound n k q J + i + 1) - e
              ((((q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + i + 1) - c j * x : 𝓞 F) : F)) := by
        push_cast; simp only [map_sub, map_mul, map_pow, map_natCast]; ring
      have H_product_rule : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
          (q : ℝ) ^ (log_scaled_ceil_bound n k q J + 1) * (3 * ‖e (x : F)‖) + aux_diameter_fn F * ‖e (x : F)‖ := by
        rw [← norm_mul, fiber_product_construction]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, Complex.norm_natCast]
        have hN : (q : ℝ) ^ (log_scaled_ceil_bound n k q J + i + 1) =
            (q : ℝ) ^ (log_scaled_ceil_bound n k q J + 1) * (q : ℝ) ^ i := by ring
        have zero_character_bounded_denominator : (0 : ℝ) ≤ (q : ℝ) ^ (log_scaled_ceil_bound n k q J + 1) := by positivity
        have := mul_le_mul_of_nonneg_left (h_inv_ge_one.trans hbx) zero_character_bounded_denominator
        rw [hN]
        linarith
      have hcU : ‖e ((c j : 𝓞 F) : F)‖ ≤ (q : ℝ) ^ (log_scaled_ceil_bound n k q J + 1) * 3 + aux_diameter_fn F := by
        have : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
            ((q : ℝ) ^ (log_scaled_ceil_bound n k q J + 1) * 3 + aux_diameter_fn F) * ‖e (x : F)‖ := by
          nlinarith
        exact le_of_mul_le_mul_right this hU
      have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ (q : ℝ) ^ (log_scaled_ceil_bound n k q J + 1) :=
          one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
      nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end
