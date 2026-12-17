import Proofs.height_bound_polynomial_generators

section

namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open bounded_height_framework.V.four_distinct_indices bounded_height_framework.One

namespace chain_of_upper_bounds

theorem submodule_unit_pow_mono {B m n : ℕ} (hB : 1 ≤ B) (h : m ≤ n) : B ^ m ≤ B ^ n :=
  Nat.pow_le_pow_right hB h

theorem le_two_pow_le_B_pow {B c : ℕ} (k : ℕ) (hB : 2 ≤ B) (hc : c ≤ 2 ^ k) : c ≤ B ^ k :=
  hc.trans (Nat.pow_le_pow_left hB k)

theorem le_self_pow_power_bound_inequalities_2 {B k : ℕ} (hB : 1 ≤ B) (hk : 1 ≤ k) : B ≤ B ^ k := by
  simpa using submodule_unit_pow_mono hB hk

theorem g_lower_bound_cubic {a B : ℕ} (h : a + 2 ≤ B) : a ^ 3 + 12 * a + 8 ≤ B ^ 3 := by
  have h3 : (a + 2) ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left h 3
  have eval_rename_sum_inr_eq_aeval_map : (a + 2) ^ 3 = a ^ 3 + 6 * a ^ 2 + 12 * a + 8 := by ring
  omega

theorem quartic_bound_by_B_pow4 {a B : ℕ} (h : a + 2 ≤ B) : 2 * a ^ 3 + 2 * a + 2 ≤ B ^ 4 := by
  have h3 := g_lower_bound_cubic h
  have e : B ^ 4 = B * B ^ 3 := by ring
  have h2 : 2 * B ^ 3 ≤ B * B ^ 3 := Nat.mul_le_mul_right _ (by omega)
  omega

theorem count_bound_exponent_6a4 {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a)
    (hW : W ≤ a ^ 3) :
    degree_bound_formula_height_bound_main_4 N s' W ≤ B ^ (6 * a + 4) := by
  unfold degree_bound_formula_height_bound_main_4
  have hB1 : 1 ≤ B := by omega
  have w_bound_by_b_pow4 : 2 * W + 1 ≤ B ^ 4 := by have := quartic_bound_by_B_pow4 hB; omega
  have h1 : (2 * W + 1) ^ N ≤ B ^ (4 * a) :=
    calc (2 * W + 1) ^ N ≤ (B ^ 4) ^ N := Nat.pow_le_pow_left w_bound_by_b_pow4 N
      _ = B ^ (4 * N) := by rw [← pow_mul]
      _ ≤ B ^ (4 * a) := submodule_unit_pow_mono hB1 (by omega)
  have h2 : (N + 1) ^ (N + s' + 1) ≤ B ^ (2 * a + 1) :=
    calc (N + 1) ^ (N + s' + 1) ≤ B ^ (N + s' + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ B ^ (2 * a + 1) := submodule_unit_pow_mono hB1 (by omega)
  have reduction_coordinate_height_dichotomy : 6 ≤ B ^ 3 := le_two_pow_le_B_pow 3 (by omega) (by norm_num)
  calc 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) ≤ B ^ 3 * B ^ (4 * a) * B ^ (2 * a + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul reduction_coordinate_height_dichotomy h1) h2
    _ = B ^ (6 * a + 4) := by rw [← pow_add, ← pow_add]; ring_nf

theorem count_bound_exponent_6a10 {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a)
    (hW : W ≤ a ^ 3) :
    bad_set_cardinality_bound N s' W ≤ B ^ (6 * a + 10) := by
  unfold bad_set_cardinality_bound
  have hc := count_bound_exponent_6a4 hB hN hs hW
  have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : degree_bound_formula_height_bound_main_4 N s' W + 1 ≤ 2 * B ^ (6 * a + 4) := by
    have := Nat.one_le_pow (6 * a + 4) B (by omega)
    omega
  have pow_k_eq_16 : 16 ≤ B ^ 4 := le_two_pow_le_B_pow 4 (by omega) (by norm_num)
  calc 8 * (N + 1) ^ 2 * (degree_bound_formula_height_bound_main_4 N s' W + 1) ≤ 8 * B ^ 2 * (2 * B ^ (6 * a + 4)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
    _ = 16 * (B ^ 2 * B ^ (6 * a + 4)) := by ring
    _ ≤ B ^ 4 * (B ^ 2 * B ^ (6 * a + 4)) := Nat.mul_le_mul_right _ pow_k_eq_16
    _ = B ^ (6 * a + 10) := by rw [← pow_add, ← pow_add]; ring_nf

theorem unary_op_bound_B_pow_8 {a B N W D l' : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3) (hD : D ≤ W)
    (hl : l' ≤ D) : aux_bound_nwdl N W D l' ≤ B ^ 8 := by
  unfold aux_bound_nwdl
  have h2 : W + N + 2 ≤ B ^ 3 := by have := g_lower_bound_cubic hB; omega
  have h3 : D + l' + 2 ≤ B ^ 4 := by have := quartic_bound_by_B_pow4 hB; omega
  calc (N + 2) * (W + N + 2) * (D + l' + 2) ≤ B * B ^ 3 * B ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) h2) h3
    _ = B ^ 8 := by ring

theorem count_bound_exponent_3 {a g B N : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) : aux_bound_ng N g ≤
    B ^ 3 := by
  unfold aux_bound_ng
  calc (N + 1) * (2 * g + N + 2) ≤ B * (2 * B) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2 * B * B := by ring
    _ ≤ B * B * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = B ^ 3 := by ring

theorem count_bound_exponent_12 {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3)
    (hD : D ≤ W)
    (hl : l' ≤ D) : combined_degree_bound_height_bound_main_4 N g W D l' ≤ B ^ 12 := by
  unfold combined_degree_bound_height_bound_main_4
  have hB1 : 1 ≤ B := by omega
  have hcs := unary_op_bound_B_pow_8 (by omega : a + 2 ≤ B) hN hW hD hl
  have height_one_spectrum_of_maximal := count_bound_exponent_3 hB hN
  have hNN : N * N ≤ B ^ 2 := by
    calc N * N ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
      _ = B ^ 2 := by ring
  have h_pow_mono : B ^ 3 ≤ B ^ 8 := submodule_unit_pow_mono hB1 (by norm_num)
  have h_is_integral_5 : B ^ 2 ≤ B ^ 8 := submodule_unit_pow_mono hB1 (by norm_num)
  have h_four_le_b_pow : 4 ≤ B ^ 8 := le_two_pow_le_B_pow 8 (by omega) (by norm_num)
  have pow_k_eq_16 : 16 ≤ B ^ 4 := le_two_pow_le_B_pow 4 (by omega) (by norm_num)
  calc 4 * (aux_bound_nwdl N W D l' + aux_bound_ng N g + N * N + 4) ≤ 16 * B ^ 8 := by omega
    _ ≤ B ^ 4 * B ^ 8 := Nat.mul_le_mul_right _ pow_k_eq_16
    _ = B ^ 12 := by ring

theorem count_bound_exponent_23 {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3)
    (hD : D ≤ W)
    (hl : l' ≤ D) : height_bound_expression_height_bound_main_4 N g W D l' ≤ B ^ 23 := by
  unfold height_bound_expression_height_bound_main_4
  have hB1 : 1 ≤ B := by omega
  have hcs := unary_op_bound_B_pow_8 (by omega : a + 2 ≤ B) hN hW hD hl
  have height_one_spectrum_of_maximal := count_bound_exponent_3 hB hN
  have h_pow_mono : B ^ 3 ≤ B ^ 8 := submodule_unit_pow_mono hB1 (by norm_num)
  have h_four_le_b_pow : 3 ≤ B ^ 8 := le_two_pow_le_B_pow 8 (by omega) (by norm_num)
  have h1 : aux_bound_nwdl N W D l' + aux_bound_ng N g + 3 ≤ 3 * B ^ 8 := by omega
  have h2 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 : aux_bound_ng N g + g + 2 ≤ 2 * B ^ 3 := by
    have := le_self_pow_power_bound_inequalities_2 hB1 (by norm_num : 1 ≤ 3)
    omega
  have h_pow_lower : 600 ≤ B ^ 10 := le_two_pow_le_B_pow 10 (by omega) (by norm_num)
  calc 100 * (aux_bound_nwdl N W D l' + aux_bound_ng N g + 3) * (N + 1) ^ 2 * (aux_bound_ng N g + g + 2)
      ≤ 100 * (3 * B ^ 8) * B ^ 2 * (2 * B ^ 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 h1) h2) h3
    _ = 600 * B ^ 13 := by ring
    _ ≤ B ^ 10 * B ^ 13 := Nat.mul_le_mul_right _ h_pow_lower
    _ = B ^ 23 := by ring

end chain_of_upper_bounds

open chain_of_upper_bounds in
theorem bounding_conditions_conjunction_holds : chain_of_upper_bounds := by
  intro a g N s' W D l' hN hs hW hD hl
  unfold bounding_exponent tower_growth_function_number_field_approximation_and_witt_vectors
  obtain ⟨B, b_def⟩ : ∃ B, a + g + 2 = B := ⟨_, rfl⟩
  rw [b_def]
  have hB : a + g + 2 ≤ B := b_def.le
  have term_bradfo : a + 2 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have etale_lifting_3 : 2 ≤ B := by omega
  have hvc := count_bound_exponent_6a10 term_bradfo hN hs hW
  have hvs := count_bound_exponent_23 hB hN hW hD hl
  have h_good_regime := count_bound_exponent_12 hB hN hW hD hl
  have hcc := count_bound_exponent_6a4 term_bradfo hN hs hW
  have hpos : ∀ k, 1 ≤ B ^ k := fun k => Nat.one_le_pow k B (by omega)
  have z_sub_x_ne_zero : 8 ≤ B ^ 3 := le_two_pow_le_B_pow 3 etale_lifting_3 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1 : B ^ (6 * a + 10) ≤ B ^ (6 * a + 49) := submodule_unit_pow_mono hB1 (by omega)
    have h2 : 2 * B ^ (6 * a + 49) ≤ B ^ (6 * a + 50) :=
      calc 2 * B ^ (6 * a + 49) ≤ B * B ^ (6 * a + 49) := Nat.mul_le_mul_right _ etale_lifting_3
        _ = B ^ (6 * a + 50) := by rw [← pow_succ']
    have h3 : 2 * B ≤ B ^ (6 * a + 49) :=
      calc 2 * B ≤ B * B := Nat.mul_le_mul_right _ etale_lifting_3
        _ = B ^ 2 := by ring
        _ ≤ B ^ (6 * a + 49) := submodule_unit_pow_mono hB1 (by omega)
    omega
  · exact hvs.trans (submodule_unit_pow_mono hB1 (by omega))
  ·
    have h1 : combined_degree_bound_height_bound_main_4 N g W D l' + 1 ≤ 2 * B ^ 12 := by have := hpos 12; omega
    have h2 : bad_set_cardinality_bound N s' W * height_bound_expression_height_bound_main_4 N g W D l' + 1 ≤ 2 * (B ^ (6 * a + 10) * B ^ 23) := by
      have h := Nat.mul_le_mul hvc hvs
      have := Nat.mul_le_mul (hpos (6 * a + 10)) (hpos 23)
      omega
    calc 2 * (combined_degree_bound_height_bound_main_4 N g W D l' + 1) * (bad_set_cardinality_bound N s' W * height_bound_expression_height_bound_main_4 N g W D l' + 1)
        ≤ 2 * (2 * B ^ 12) * (2 * (B ^ (6 * a + 10) * B ^ 23)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
      _ = 8 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := by ring
      _ ≤ B ^ 3 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := Nat.mul_le_mul_right _ z_sub_x_ne_zero
      _ = B ^ (6 * a + 48) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := submodule_unit_pow_mono hB1 (by omega)
  ·
    have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : B ^ 2 ≤ B ^ (6 * a + 4) := submodule_unit_pow_mono hB1 (by omega)
    have := hpos 2
    calc degree_bound_formula_height_bound_main_4 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ 8 * B ^ (6 * a + 4) := by omega
      _ ≤ B ^ 3 * B ^ (6 * a + 4) := Nat.mul_le_mul_right _ z_sub_x_ne_zero
      _ = B ^ (6 * a + 7) := by rw [← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := submodule_unit_pow_mono hB1 (by omega)
  ·
    have hc := g_lower_bound_cubic term_bradfo
    have ht := quartic_bound_by_B_pow4 term_bradfo
    have h_w_plus_one : W + 1 ≤ B ^ 3 := by omega
    have h1 : D + l' + N + 2 ≤ B ^ 4 := by omega
    have h4 : 4 ≤ B ^ 2 := le_two_pow_le_B_pow 2 etale_lifting_3 (by norm_num)
    calc 4 * (W + 1) * (D + l' + N + 2) ≤ B ^ 2 * B ^ 3 * B ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul h4 h_w_plus_one) h1
      _ = B ^ 9 := by ring
      _ ≤ B ^ (6 * a + 50) := submodule_unit_pow_mono hB1 (by omega)
  ·
    exact submodule_unit_pow_mono hB1 (by nlinarith)

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
