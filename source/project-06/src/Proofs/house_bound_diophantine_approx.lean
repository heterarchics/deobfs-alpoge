import Proofs.diophantine_height_bounds_2

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open bounded_height_framework.height_bound_monomial_system (log_house)
open bounded_height_framework.E.diophantine_approximation_main_4 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula decay_rate_formula sum_lo_sq_times scaled_k_pow8 four_times_k node_scale_map weight_vector_witt_vector_weight_filtration shifted_ratio conditional_index log_scaled_ceil_bound)

private theorem exists_root_dominated_sequence_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ aux_diameter_fn F := by
  unfold aux_diameter_fn; positivity

private theorem house_power_bound (hH : house_bound_and_subadditive_height) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ finsupp_from_fin_function q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (finsupp_from_fin_function q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have hfl : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
  constructor
  · have h2 := Nat.pow_log_le_self q (Nat.one_le_iff_ne_zero.mp hfl)
    have h3 : ((q ^ finsupp_from_fin_function q x : ℕ) : ℝ) ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast h2
    push_cast at h3
    exact h3.trans (Nat.floor_le (by linarith))
  · have h2 := Nat.lt_pow_succ_log_self hq.one_lt ⌊house (x : F)⌋₊
    have h3 : ((⌊house (x : F)⌋₊ : ℕ) : ℝ) + 1 ≤ ((q ^ (finsupp_from_fin_function q x + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    have h4 := Nat.lt_floor_add_one (house (x : F))
    linarith

private theorem log_house_bound_diophantine_approximation_main_9_3 {F : Type} [Field F] [NumberField F] {y : 𝓞 F} {B : ℝ} {q m : ℕ} (hq : 1 ≤ q)
    (hB : 1 ≤ B) (h : house (y : F) ≤ B * (q : ℝ) ^ m) : log_house y - m * Real.log q ≤ Real.log B := by
  have hqm : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hq)
  have hmax : max 1 (house (y : F)) ≤ B * (q : ℝ) ^ m := max_le (by nlinarith) h
  have h2 := Real.log_le_log (lt_max_of_lt_left one_pos) hmax
  rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at h2
  simp only [bounded_height_framework.height_bound_monomial_system.log_house]
  linarith

private theorem product_bound_via_chain {Q' : ℕ} {x L J : ℝ} (hx : x ≤ L) (hL : Q' * L ≤ J) : Q' * x ≤ J :=
  (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans hL

theorem case_a_two_three_inequalities_alias : case_a_two_three_inequalities := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c left_kernel_of_one_minus_eps hq h_intro_7 _ h_one_le_gr hz h_u_exists_4 lin_diff_eq j a ha
  set x := z (u j)
  set i := finsupp_from_fin_function q x
  have hx : x ≠ 0 := (h_u_exists_4 j).1
  have hk : (0 : ℝ) < four_times_k k := by
    have : 0 < k := lt_of_lt_of_le hn hnk
    unfold four_times_k; push_cast; positivity
  have h_log_inverse_eq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hr0 := exists_root_dominated_sequence_nonneg F
  have hB : (1 : ℝ) ≤ 3 + aux_diameter_fn F := by linarith
  obtain ⟨h_inv_ge_one, h_house_power⟩ := house_power_bound hH hq hx
  rcases ha with rfl | rfl
  ·
    have hden : (degree_bound_assignment (s := s) n k q J τ z u (nonzero_label j () 2) : ℝ) = i + 1 := by
      show ((finsupp_from_fin_function q (z (u j)) + 1 : ℕ) : ℝ) = _; push_cast; rfl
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
    · refine product_bound_via_chain ?_ h_one_le_gr
      have hnum : algebraic_value_assignment (s := s) n k q J z u c (nonzero_label j () 2) =
          (q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + i + 1) - c j * x := rfl
      rw [hnum]
      have hcast : ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine log_house_bound_diophantine_approximation_main_9_3 hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + i + 1) - c j * x) 1).2.2.1
      rw [hw]
      calc w (((q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + i + 1) - c j * x : 𝓞 F) : F) ≤ aux_diameter_fn F * w (x : F) := lin_diff_eq j w
        _ ≤ aux_diameter_fn F * house (x : F) := mul_le_mul_of_nonneg_left ((hH F x x).2.1 w) hr0
        _ ≤ aux_diameter_fn F * (q : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_left h_house_power.le hr0
        _ ≤ (3 + aux_diameter_fn F) * (q : ℝ) ^ (i + 1) := by
          have : (0 : ℝ) ≤ (q : ℝ) ^ (i + 1) := by positivity
          nlinarith
  ·
    have hden : (degree_bound_assignment (s := s) n k q J τ z u (nonzero_label j () 3) : ℝ) = log_scaled_ceil_bound n k q J + 1 := by
      show ((log_scaled_ceil_bound n k q J + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have h_measure_bound_2 : evaluation_with_poly_map (s := s) n k τ u (nonzero_label j () 3) * (four_times_k k * J) = (1 / (count_bound_formula n k : ℝ) + 2 * decay_rate_formula k) * J := by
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
    · refine product_bound_via_chain ?_ h_one_le_gr
      have hnum : algebraic_value_assignment (s := s) n k q J z u c (nonzero_label j () 3) = c j := rfl
      rw [hnum]
      have hcast : ((log_scaled_ceil_bound n k q J : ℝ) + 1) = ((log_scaled_ceil_bound n k q J + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine log_house_bound_diophantine_approximation_main_9_3 hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F (c j) 1).2.2.1
      rw [hw, ← w.norm_embedding_eq]
      set e := w.embedding
      have hU : 0 < ‖e (x : F)‖ := by
        rw [norm_pos_iff, map_ne_zero]
        exact_mod_cast hx
      have hbx : house (x : F) ≤ 3 * ‖e (x : F)‖ := (h_u_exists_4 j).2 e
      have hsx : ‖e ((((q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + i + 1) - c j * x : 𝓞 F) : F))‖ ≤ aux_diameter_fn F * ‖e (x : F)‖ := by
        rw [w.norm_embedding_eq, w.norm_embedding_eq]; exact lin_diff_eq j w
      have fiber_product_construction : e ((c j : 𝓞 F) : F) * e (x : F) =
          (q : ℂ) ^ (log_scaled_ceil_bound n k q J + i + 1) - e ((((q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + i + 1) - c j * x : 𝓞 F) : F)) := by
        push_cast; simp only [map_sub, map_mul, map_pow, map_natCast]; ring
      have H_product_rule : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
          (q : ℝ) ^ (log_scaled_ceil_bound n k q J + 1) * (3 * ‖e (x : F)‖) + aux_diameter_fn F * ‖e (x : F)‖ := by
        rw [← norm_mul, fiber_product_construction]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, Complex.norm_natCast]
        have hN : (q : ℝ) ^ (log_scaled_ceil_bound n k q J + i + 1) = (q : ℝ) ^ (log_scaled_ceil_bound n k q J + 1) * (q : ℝ) ^ i := by ring
        have zero_character_bounded_denominator : (0 : ℝ) ≤ (q : ℝ) ^ (log_scaled_ceil_bound n k q J + 1) := by positivity
        have := mul_le_mul_of_nonneg_left (h_inv_ge_one.trans hbx) zero_character_bounded_denominator
        rw [hN]
        linarith
      have hcU : ‖e ((c j : 𝓞 F) : F)‖ ≤ (q : ℝ) ^ (log_scaled_ceil_bound n k q J + 1) * 3 + aux_diameter_fn F := by
        have : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤ ((q : ℝ) ^ (log_scaled_ceil_bound n k q J + 1) * 3 + aux_diameter_fn F) * ‖e (x : F)‖ := by
          nlinarith
        exact le_of_mul_le_mul_right this hU
      have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ (q : ℝ) ^ (log_scaled_ceil_bound n k q J + 1) := one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
      nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
