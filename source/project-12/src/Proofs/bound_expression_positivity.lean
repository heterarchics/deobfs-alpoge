import Proofs.pair_correlation_complexity

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.E.pair_correlation_complexity
namespace bound_expression_positivity

theorem one_le_pow_of_one_le_bound_expression_positivity (a : ℝ) (ha : 1 ≤ a) : ∀ n : ℕ, 1 ≤ a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have := one_le_pow_of_one_le_bound_expression_positivity a ha n
    nlinarith

theorem two_le_two_b_pow_b (b : ℕ) (hb : 1 ≤ b) : (2 : ℝ) ≤ (2 * (b : ℝ)) ^ b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [pow_succ]
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have h1 : (2 : ℝ) ≤ 2 * ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : (1 : ℝ) ≤ (2 * ((c + 1 : ℕ) : ℝ)) ^ c := one_le_pow_of_one_le_bound_expression_positivity _ (by linarith) c
  nlinarith

theorem max_bound_times_six_nonneg (b : ℕ) : 0 ≤ max_bound_times_six b := by
  have h : 0 ≤ bound_expr b (linear_bound_13b_plus_1 b) := by unfold bound_expr combined_param base_exp_two_b_pow_b; positivity
  unfold max_bound_times_six
  have := le_max_right (max (max (total_bound b (linear_bound_13b_plus_1 b)) (total_bound_2 b (linear_bound_13b_plus_1 b))) (sum_of_bounds b (linear_bound_13b_plus_1 b))) (bound_expr b (linear_bound_13b_plus_1 b))
  linarith

theorem upper_bound_bound_expression_positivity (b : ℕ) (hb : 1 ≤ b) : max_bound_times_six b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
  have hB : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hX := two_le_two_b_pow_b b hb
  have hc0 : |linear_bound_13b_plus_1 b| = 65 * (b : ℝ) + 5 := by
    unfold linear_bound_13b_plus_1
    rw [abs_of_nonneg (by positivity)]
    ring
  have etale_lifting_3 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  have f1 : (b : ℝ) * (2 * (b : ℝ)) ^ b ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_right etale_lifting_3 (by linarith)
  have pair_zero_eq_encode_decode_state : (b : ℝ) ^ 2 * 2 ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have f2 : 2 * (b : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have parametric_hypotheses_imply_cardinality_bound : (2 : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have hT : bound_expr b (linear_bound_13b_plus_1 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [bound_expr, combined_param, base_exp_two_b_pow_b, hc0]; nlinarith
  have h_coeff_bound_5 : sum_of_bounds b (linear_bound_13b_plus_1 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [sum_of_bounds, bound_expr, bound_expr_2, combined_param, scaled_exp_8b, base_exp_two_b_pow_b, hc0]; nlinarith
  have h_le_smul_symm : total_bound b (linear_bound_13b_plus_1 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [total_bound, sum_of_bounds, bound_expr, bound_expr_2, bound_with_abs_C0, scaled_exp_8b_alt, combined_param, scaled_exp_8b, base_exp_two_b_pow_b, hc0]; nlinarith
  have h_local_bound : total_bound_2 b (linear_bound_13b_plus_1 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [total_bound_2, sum_of_bounds, bound_expr, bound_expr_2, bound_with_abs_C0, scaled_exp_8b_alt, combined_param, scaled_exp_8b, base_exp_two_b_pow_b, hc0]; nlinarith
  have hmax := max_le (max_le (max_le h_le_smul_symm h_local_bound) h_coeff_bound_5) hT
  unfold max_bound_times_six
  nlinarith

theorem bounds_bound_expression_positivity (b k : ℕ) (hk : 1 ≤ k) : 0 < epsilon_bound_pair_correlation_complexity b k ∧ epsilon_bound_pair_correlation_complexity b k ≤ 1 ∧
    100 * ((b : ℝ) + 1) * epsilon_bound_pair_correlation_complexity b k ≤ 1 ∧ max_bound_times_six b * k * epsilon_bound_pair_correlation_complexity b k ≤ 1 / k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc := max_bound_times_six_nonneg b
  have h_pair_elim : 0 ≤ max_bound_times_six b * k := mul_nonneg hc (by linarith)
  have hc1 : 0 < max_bound_times_six b * k + 1 := by linarith
  have hp : (0 : ℝ) < 100 * ((b : ℝ) + 1) := by positivity
  have h1 : 0 < 1 / (100 * ((b : ℝ) + 1)) := by positivity
  have h2 : 0 < (1 / (k : ℝ)) / (max_bound_times_six b * k + 1) := div_pos (by positivity) hc1
  have e0 : 0 < epsilon_bound_pair_correlation_complexity b k := by unfold epsilon_bound_pair_correlation_complexity; exact lt_min one_pos (lt_min h1 h2)
  have e1 : epsilon_bound_pair_correlation_complexity b k ≤ 1 := by unfold epsilon_bound_pair_correlation_complexity; exact min_le_left _ _
  have e2 : epsilon_bound_pair_correlation_complexity b k ≤ 1 / (100 * ((b : ℝ) + 1)) := by
    unfold epsilon_bound_pair_correlation_complexity; exact (min_le_right _ _).trans (min_le_left _ _)
  have ratio_bilinear_derivation_difference : epsilon_bound_pair_correlation_complexity b k ≤ (1 / (k : ℝ)) / (max_bound_times_six b * k + 1) := by
    unfold epsilon_bound_pair_correlation_complexity; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e0, e1, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left e2 hp.le
    rwa [mul_one_div_cancel hp.ne'] at this
  · have h3 := mul_le_mul_of_nonneg_left ratio_bilinear_derivation_difference h_pair_elim
    have h4 : max_bound_times_six b * k * ((1 / (k : ℝ)) / (max_bound_times_six b * k + 1)) ≤ 1 / k := by
      rw [← mul_div_assoc, div_le_iff₀ hc1]
      have : (0 : ℝ) ≤ 1 / k := by positivity
      nlinarith
    linarith

def denominator_bound_bound_expression_positivity (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def linear_factor_bound_expression_positivity (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * denominator_bound_bound_expression_positivity b k + 2 * b)
def exponential_factor (b n k : ℕ) : ℕ := (3 ^ (25 + b) * denominator_bound_bound_expression_positivity b k ^ (b + 2)) ^ (8 * n ^ 2)
def composite_factor (b n k : ℕ) : ℕ := 7 * n * exponential_factor b n k * b * denominator_bound_bound_expression_positivity b k ^ 3 * linear_factor_bound_expression_positivity b n k ^ 2

theorem complexity_bound_nat_formula (b n k : ℕ) :
    complexity_bound_pair_correlation_complexity b n k = 100 * b * n * denominator_bound_bound_expression_positivity b k ^ 3 * linear_factor_bound_expression_positivity b n k * composite_factor b n k ^ (2 * b) + 100 := rfl

theorem pm {a a' m m' : ℕ} (ha : 1 ≤ a) (h : a ≤ a') (hm : m ≤ m') : a ^ m ≤ a' ^ m' :=
  le_trans (Nat.pow_le_pow_left h m) (Nat.pow_le_pow_right (by omega) hm)

section mono
variable {b b' n n' k k' : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) (h_place_height_2 : b ≤ b') (hnn : n ≤ n') (degree_le_x : k ≤ k')
include hb hk in
theorem denominator_bound_pos_bound_expression_positivity : 0 < denominator_bound_bound_expression_positivity b k := by
  unfold denominator_bound_bound_expression_positivity
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos b)) (by omega)) (Nat.succ_pos _)
include hb h_place_height_2 degree_le_x in
theorem denominator_bound_mono : denominator_bound_bound_expression_positivity b k ≤ denominator_bound_bound_expression_positivity b' k' := by
  unfold denominator_bound_bound_expression_positivity
  have hx : (2 * b) ^ b ≤ (2 * b') ^ b' := pm (by omega) (by omega) h_place_height_2
  gcongr
include hb hk h_place_height_2 hnn degree_le_x in
theorem linear_factor_mono : linear_factor_bound_expression_positivity b n k ≤ linear_factor_bound_expression_positivity b' n' k' := by
  unfold linear_factor_bound_expression_positivity
  have := denominator_bound_mono hb h_place_height_2 degree_le_x
  gcongr
include hb hn hk in
theorem expr_a_positivity : 0 < linear_factor_bound_expression_positivity b n k := by
  unfold linear_factor_bound_expression_positivity
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
include hb hk in
theorem expr_b_positivity : 0 < exponential_factor b n k := by
  unfold exponential_factor
  exact pow_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (denominator_bound_pos_bound_expression_positivity hb hk) _)) _
include hb hk h_place_height_2 hnn degree_le_x in
theorem expr_b_monotonicity : exponential_factor b n k ≤ exponential_factor b' n' k' := by
  unfold exponential_factor
  have h1 : 3 ^ (25 + b) ≤ 3 ^ (25 + b') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : denominator_bound_bound_expression_positivity b k ^ (b + 2) ≤ denominator_bound_bound_expression_positivity b' k' ^ (b' + 2) := pm (denominator_bound_pos_bound_expression_positivity hb hk) (denominator_bound_mono hb h_place_height_2 degree_le_x) (by omega)
  have h3 : 3 ^ (25 + b) * denominator_bound_bound_expression_positivity b k ^ (b + 2) ≤ 3 ^ (25 + b') * denominator_bound_bound_expression_positivity b' k' ^ (b' + 2) := Nat.mul_le_mul h1 h2
  have h4 : 8 * n ^ 2 ≤ 8 * n' ^ 2 := by gcongr
  exact pm (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (denominator_bound_pos_bound_expression_positivity hb hk) _)) h3 h4
include hb hn hk in
theorem expr_c_positivity : 0 < composite_factor b n k := by
  unfold composite_factor
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
    (expr_b_positivity hb hk)) (by omega)) (pow_pos (denominator_bound_pos_bound_expression_positivity hb hk) _)) (pow_pos (expr_a_positivity hb hn hk) _)
include hb hn hk h_place_height_2 hnn degree_le_x in
theorem expr_c_monotonicity : composite_factor b n k ≤ composite_factor b' n' k' := by
  unfold composite_factor
  have h1 := expr_b_monotonicity (n := n) (n' := n') hb hk h_place_height_2 hnn degree_le_x
  have h2 := denominator_bound_mono hb h_place_height_2 degree_le_x
  have h3 := linear_factor_mono hb hk h_place_height_2 hnn degree_le_x
  gcongr
include hb hn hk h_place_height_2 hnn degree_le_x in
theorem expr_d_monotonicity : complexity_bound_pair_correlation_complexity b n k ≤ complexity_bound_pair_correlation_complexity b' n' k' := by
  rw [complexity_bound_nat_formula, complexity_bound_nat_formula]
  have h2 := denominator_bound_mono hb h_place_height_2 degree_le_x
  have h3 := linear_factor_mono hb hk h_place_height_2 hnn degree_le_x
  have h4 : composite_factor b n k ^ (2 * b) ≤ composite_factor b' n' k' ^ (2 * b') :=
    pm (expr_c_positivity hb hn hk) (expr_c_monotonicity hb hn hk h_place_height_2 hnn degree_le_x) (by omega)
  gcongr
end mono

theorem expr_d_degenerate_case (b n k : ℕ) (h : b * n * k = 0) : complexity_bound_pair_correlation_complexity b n k = 100 := by
  rw [complexity_bound_nat_formula]
  rcases Nat.mul_eq_zero.1 h with h | h
  · rcases Nat.mul_eq_zero.1 h with h | h <;> simp [h]
  · simp [h, denominator_bound_bound_expression_positivity]

theorem computable_add_bounded_height_framework {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x + g x :=
  Primrec.nat_add.to_comp.comp hf hg
theorem computable_mul_bounded_height_framework {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x * g x :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem computable_pow_bounded_height_framework {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x ^ g x :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computable_const_bound_expression_positivity (c : ℕ) : Computable fun _ : ℕ => c := Computable.const c

end bound_expression_positivity

open bound_expression_positivity in
theorem epsilon_bound_polynomial_property : epsilon_bound_property :=
  ⟨fun b hb => ⟨max_bound_times_six_nonneg b, upper_bound_bound_expression_positivity b hb⟩, fun b k hk => bounds_bound_expression_positivity b k hk⟩

open bound_expression_positivity in
theorem monotonicity_complexity_bound : monotonicity_of_pair_correlation_complexity := by
  intro b b' n n' k k' h_place_height_2 hnn degree_le_x
  by_cases h : b * n * k = 0
  · rw [expr_d_degenerate_case b n k h, complexity_bound_nat_formula]
    exact Nat.le_add_left _ _
  · have hb : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    exact expr_d_monotonicity hb hn hk h_place_height_2 hnn degree_le_x

open bound_expression_positivity in
theorem computability_diagonal_complexity : computability_of_diagonal_complexity := by
  have fiber_product_construction : Computable fun k : ℕ => k := Computable.id
  have hb : Computable fun k : ℕ => k ^ 2 := computable_pow_bounded_height_framework fiber_product_construction (computable_const_bound_expression_positivity 2)
  have hE : Computable fun k : ℕ => denominator_bound_bound_expression_positivity (k ^ 2) k := by
    have h := computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 100) (computable_add_bounded_height_framework hb (computable_const_bound_expression_positivity 1))) fiber_product_construction)
      (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity (10 ^ 4)) (computable_pow_bounded_height_framework hb (computable_const_bound_expression_positivity 2))) (computable_pow_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) hb) hb)) fiber_product_construction) (computable_const_bound_expression_positivity 1))
    exact h
  have hA : Computable fun k : ℕ => linear_factor_bound_expression_positivity (k ^ 2) k k := by
    have h := computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 4) fiber_product_construction) (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_const_bound_expression_positivity 5) (computable_mul_bounded_height_framework (computable_add_bounded_height_framework hb (computable_const_bound_expression_positivity 2)) hE)) (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) hb))
    exact h
  have hH : Computable fun k : ℕ => exponential_factor (k ^ 2) k k := by
    have h := computable_pow_bounded_height_framework (computable_mul_bounded_height_framework (computable_pow_bounded_height_framework (computable_const_bound_expression_positivity 3) (computable_add_bounded_height_framework (computable_const_bound_expression_positivity 25) hb)) (computable_pow_bounded_height_framework hE (computable_add_bounded_height_framework hb (computable_const_bound_expression_positivity 2))))
      (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 8) (computable_pow_bounded_height_framework fiber_product_construction (computable_const_bound_expression_positivity 2)))
    exact h
  have hY : Computable fun k : ℕ => composite_factor (k ^ 2) k k := by
    have h := computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 7) fiber_product_construction) hH) hb) (computable_pow_bounded_height_framework hE (computable_const_bound_expression_positivity 3))) (computable_pow_bounded_height_framework hA (computable_const_bound_expression_positivity 2))
    exact h
  have h := computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 100) hb) fiber_product_construction) (computable_pow_bounded_height_framework hE (computable_const_bound_expression_positivity 3))) hA)
    (computable_const_bound_expression_positivity 100)
  have h' : Computable fun k : ℕ =>
      100 * k ^ 2 * k * denominator_bound_bound_expression_positivity (k ^ 2) k ^ 3 * linear_factor_bound_expression_positivity (k ^ 2) k k * composite_factor (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    have h2 := computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 100) hb) fiber_product_construction) (computable_pow_bounded_height_framework hE (computable_const_bound_expression_positivity 3))) hA)
      (computable_pow_bounded_height_framework hY (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) hb))) (computable_const_bound_expression_positivity 100)
    exact h2
  have heq : diagonal_complexity = fun k : ℕ =>
      100 * k ^ 2 * k * denominator_bound_bound_expression_positivity (k ^ 2) k ^ 3 * linear_factor_bound_expression_positivity (k ^ 2) k k * composite_factor (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    funext k; exact complexity_bound_nat_formula (k ^ 2) k k
  unfold computability_of_diagonal_complexity
  rw [heq]
  exact h'

end bounded_height_framework.E.pair_correlation_complexity
