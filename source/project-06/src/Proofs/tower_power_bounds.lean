import Proofs.diophantine_size_bounds
import Proofs.tower_function_monotonicity

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds_3
open diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_roth_theorem bounded_height_framework.transcendence_degree_height_bounds.tower_function_monotonicity

namespace tower_power_bounds

variable {P a b u v k g x : ℕ}

theorem sum_of_power_bounds_tower_power_bounds (hP : 2 ≤ P) (ha : a ≤ P ^ u) (hb : b ≤ P ^ v) (hu : 1 ≤ u) (boolean_component_weight : 1 ≤ v) :
    a + b ≤ P ^ (u + v) := by
  have h1 : 2 ≤ P ^ u := hP.trans (Nat.le_self_pow (by omega) P)
  have h2 : 2 ≤ P ^ v := hP.trans (Nat.le_self_pow (by omega) P)
  rw [pow_add]
  nlinarith

theorem nat_pow_product_bound (ha : a ≤ P ^ u) (hb : b ≤ P ^ v) : a * b ≤ P ^ (u + v) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

theorem le_pow_mul_le_pow_mul (ha : a ≤ P ^ u) (k : ℕ) : a ^ k ≤ P ^ (u * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left ha k

theorem tower_bound_implies_power_bound (hP : 2 ≤ P) {h y : ℕ} (ha : a ≤ sub_fin_succ h y) : a ≤ P ^ sub_fin_succ h y :=
  ha.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hP _))

theorem two_pow_tower_bound (hP : 2 ≤ P) {h y : ℕ} (ha : a ≤ sub_fin_succ h y) : 2 ^ a ≤ P ^ sub_fin_succ h y :=
  (Nat.pow_le_pow_right (by norm_num) ha).trans (Nat.pow_le_pow_left hP _)

theorem tower_one_is_at_least_one (h y : ℕ) : 1 ≤ sub_fin_succ (h + 1) y := by
  change 1 ≤ 2 ^ sub_fin_succ h y
  exact Nat.one_le_two_pow

theorem tower_sum_bound (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ sub_fin_succ (h + 1) y)
    (hb : b ≤ P ^ sub_fin_succ (h + 1) y') (hyz : y + 1 ≤ z) (h_mul_cancel : y' + 1 ≤ z) : a + b ≤ P ^ sub_fin_succ (h + 1) z :=
  (sum_of_power_bounds_tower_power_bounds hP ha hb (tower_one_is_at_least_one h y) (tower_one_is_at_least_one h y')).trans
    (Nat.pow_le_pow_right (by omega) (tower_succ_bound_sum le_rfl le_rfl hyz h_mul_cancel))

theorem tower_product_bound_tower_power_bounds (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ sub_fin_succ (h + 1) y)
    (hb : b ≤ P ^ sub_fin_succ (h + 1) y') (hyz : y + 1 ≤ z) (h_mul_cancel : y' + 1 ≤ z) : a * b ≤ P ^ sub_fin_succ (h + 1) z :=
  (nat_pow_product_bound ha hb).trans (Nat.pow_le_pow_right (by omega) (tower_succ_bound_sum le_rfl le_rfl hyz h_mul_cancel))

theorem tower_power_bound_tower_power_bounds (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ sub_fin_succ (h + 2) y) (hk : k ≤ sub_fin_succ (h + 2) y')
    (hyz : y + 1 ≤ z) (h_mul_cancel : y' + 1 ≤ z) : a ^ k ≤ P ^ sub_fin_succ (h + 2) z :=
  (le_pow_mul_le_pow_mul ha k).trans (Nat.pow_le_pow_right (by omega)
    ((Nat.mul_le_mul_left _ hk).trans (tower_succ2_bound_product le_rfl le_rfl hyz h_mul_cancel)))

theorem tower_sum_subadditivity (h a b : ℕ) : sub_fin_succ (h + 1) a + sub_fin_succ (h + 1) b ≤ sub_fin_succ (h + 1) (a + b + 1) :=
  tower_succ_bound_sum le_rfl le_rfl (by omega) (by omega)

theorem log_two_le_exp {p e : ℕ} (h : p ≤ 2 ^ e) : Nat.log 2 p ≤ e :=
  (Nat.log_mono_right h).trans_eq (Nat.log_pow (by norm_num) e)

theorem tower_factorial_identity (N : ℕ+) (S : ℕ) : ((lift_scale_factor N S : ℕ+) : ℕ) = ((N : ℕ) * (2 ^ S).factorial) ^ S := by
  simp only [lift_scale_factor, PNat.pow_coe, PNat.mul_coe]
  try rfl

theorem sum_of_counting_terms_bound {N : ℕ+} {e : ℕ} (hN : (N : ℕ) ≤ 2 ^ e) (S : ℕ) :
    ((lift_scale_factor N S : ℕ+) : ℕ) ≤ 2 ^ ((e + S * 2 ^ S) * S) := by
  rw [tower_factorial_identity, pow_mul, pow_add, pow_mul]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul hN (Nat.factorial_le_pow _)) S

theorem product_power_two_bound {A B C D : ℕ+} {a b c d : ℕ} (n : ℕ) (hA : (A : ℕ) ≤ 2 ^ a) (hB : (B : ℕ) ≤ 2 ^ b)
    (hC : (C : ℕ) ≤ 2 ^ c) (hD : (D : ℕ) ≤ 2 ^ d) : ((A * (B ^ n * C) * D : ℕ+) : ℕ) ≤ 2 ^ (a + (b * n + c) + d) := by
  simp only [PNat.mul_coe, PNat.pow_coe]
  rw [pow_add, pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul hA (Nat.mul_le_mul (Nat.pow_le_pow_left hB n) hC)) hD

theorem x_closed_form (hX : step_three g + threshold_power (g + 1) 2 = x) : x = (10 ^ 10 + 10 ^ 6) * (g + 2) ^ 2 := by
  rw [← hX, step_three, threshold_power]
  ring

theorem lower_bounds_on_x (hX : step_three g + threshold_power (g + 1) 2 = x) :
    10 ^ 6 ≤ x ∧ g + 1 ≤ x ∧ ∀ a, g ≤ a → x + 3 * a + 100 ≤ 10 ^ 11 * (a + 1) ^ 2 := by
  have e := x_closed_form hX
  have hp : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  refine ⟨by rw [e]; nlinarith, by rw [e]; nlinarith, fun a ha => ?_⟩
  have h1 : (g + 2) ^ 2 ≤ 4 * (a + 1) ^ 2 := by nlinarith
  have h2 : 3 * a + 100 ≤ 100 * (a + 1) ^ 2 := by nlinarith
  rw [e]
  generalize (g + 2) ^ 2 = p at h1 ⊢
  generalize (a + 1) ^ 2 = s at h1 h2 ⊢
  linarith

theorem tower_two_x_lower_bound (hX : step_three g + threshold_power (g + 1) 2 = x) :
    10 ^ 15 ≤ sub_fin_succ 2 x ∧ (0 + 11) ^ (2 * 9) ≤ sub_fin_succ 2 x := by
  have h := (lower_bounds_on_x hX).1
  have h_size_bound : 2 ^ 64 ≤ sub_fin_succ 1 x := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 64 ≤ x by omega)
  exact ⟨tower_monotone_both_args_tower_function_monotonicity (h := 1) ((by norm_num : 10 ^ 15 ≤ 2 ^ 64).trans h_size_bound) (by norm_num) le_rfl,
    tower_monotone_both_args_tower_function_monotonicity (h := 1) ((by norm_num : (0 + 11) ^ (2 * 9) ≤ 2 ^ 64).trans h_size_bound) (by norm_num) le_rfl⟩

theorem tower_one_x_lower_bound (hX : step_three g + threshold_power (g + 1) 2 = x) : g + 1 + threshold_power (g + 1) 5 ≤ sub_fin_succ 1 x := by
  have e := x_closed_form hX
  have hm : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
  have h1 : 1000 * (g + 2) ≤ 2 ^ (10 + (g + 2)) := by
    rw [pow_add]
    exact Nat.mul_le_mul (by norm_num) hm.le
  have h5 : (1000 * (g + 2)) ^ 5 ≤ 2 ^ ((10 + (g + 2)) * 5) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h1 5
  have hg : g + 1 ≤ (1000 * (g + 2)) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  have hsum : g + 1 + (1000 * (g + 2)) ^ 5 ≤ 2 ^ ((10 + (g + 2)) * 5 + 1) := by
    have e2 : 2 ^ ((10 + (g + 2)) * 5 + 1) = 2 ^ ((10 + (g + 2)) * 5) * 2 := pow_succ _ _
    omega
  have hx : (10 + (g + 2)) * 5 + 1 ≤ x := by rw [e]; nlinarith
  change g + 1 + (1000 * (g + 1 + 1)) ^ 5 ≤ 2 ^ x
  exact hsum.trans (Nat.pow_le_pow_right (by norm_num) hx)

theorem unary_op_bound_B_pow_8 (hX : step_three g + threshold_power (g + 1) 2 = x) : size (g + 1 + threshold_power (g + 1) 5) ≤ sub_fin_succ 3 x :=
  (tower_monotone_right 2 (tower_one_x_lower_bound hX)).trans_eq (tower_composition_tower_function_monotonicity 1 x 2)

theorem equals_tower_two_x (hX : step_three g + threshold_power (g + 1) 2 = x) : size_bound_g g = sub_fin_succ 2 x := by
  rw [size_bound_g, hX]
  rfl

theorem bound_tower_three (hX : step_three g + threshold_power (g + 1) 2 = x) : objective_function g ≤ sub_fin_succ 3 (x + 1) := by
  rw [objective_function, equals_tower_two_x hX]
  exact two_pow_a_le_bound (tower_succ_bound_add le_rfl le_rfl)

theorem size_bound_for_iterated_operation (hX : step_three g + threshold_power (g + 1) 2 = x) (hk : k ≤ 5) :
    size (objective_function g + threshold_power (objective_function g) k) ≤ sub_fin_succ 5 (x + 7) := by
  have hR := bound_tower_three hX
  have reduction_coordinate_height_dichotomy := (lower_bounds_on_x hX).1
  generalize objective_function g = R at hR ⊢
  rw [threshold_power]
  have hR1 : R + 1 ≤ sub_fin_succ 3 (x + 2) := tower_succ_bound_add hR le_rfl
  have h_finrank_bound_4 : 1000 ≤ sub_fin_succ 3 x := tower_le_implies_le_of_le (by omega)
  have hm : 1000 * (R + 1) ≤ sub_fin_succ 3 (x + 3) := tower_succ2_bound_product h_finrank_bound_4 hR1 (by omega) (by omega)
  have exponential_inverse_for_level_two := tower_succ2_bound_product hm hm (by omega : x + 3 + 1 ≤ x + 4) (by omega)
  have exp_inv_level_two := tower_succ2_bound_product exponential_inverse_for_level_two exponential_inverse_for_level_two (by omega : x + 4 + 1 ≤ x + 5) (by omega)
  have h_max_lt_chain : (1000 * (R + 1)) ^ 5 ≤ sub_fin_succ 3 (x + 6) := by
    calc (1000 * (R + 1)) ^ 5 = 1000 * (R + 1) * (1000 * (R + 1)) * (1000 * (R + 1) * (1000 * (R + 1))) *
          (1000 * (R + 1)) := by ring
      _ ≤ sub_fin_succ 3 (x + 6) := tower_succ2_bound_product exp_inv_level_two hm (by omega) (by omega)
  have main_conjunction_third_group_holds : (1000 * (R + 1)) ^ k ≤ sub_fin_succ 3 (x + 6) := (Nat.pow_le_pow_right (by omega) hk).trans h_max_lt_chain
  have hs : R + (1000 * (R + 1)) ^ k ≤ sub_fin_succ 3 (x + 7) := tower_succ_bound_sum hR main_conjunction_third_group_holds (by omega) (by omega)
  exact (tower_monotone_right 2 hs).trans_eq (tower_composition_tower_function_monotonicity 3 (x + 7) 2)

theorem nat_value_tower_bound (hX : step_three g + threshold_power (g + 1) 2 = x) : ((prime_factor_bound_diophantine_height_bounds_5 g : ℕ+) : ℕ) ≤ 2 ^ sub_fin_succ 4 (x + 2) := by
  rw [prime_factor_bound_diophantine_height_bounds_5]
  refine (sum_of_counting_terms_bound (e := 0) (by simp) _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have hS := unary_op_bound_B_pow_8 hX
  generalize size (g + 1 + threshold_power (g + 1) 5) = S at hS ⊢
  have alg_dep_matroid_closure : S ≤ sub_fin_succ 4 x := tower_monotone_both_args_tower_function_monotonicity hS (by norm_num) le_rfl
  have h2 : 2 ^ S ≤ sub_fin_succ 4 x := two_pow_a_le_bound hS
  rw [Nat.zero_add]
  exact tower_succ2_bound_product (tower_succ2_bound_product (z := x + 1) alg_dep_matroid_closure h2 (by omega) (by omega)) alg_dep_matroid_closure (by omega) (by omega)

theorem polynomial_tower_inequality {e S y : ℕ} (he : e ≤ sub_fin_succ 6 y) (hS : S ≤ sub_fin_succ 5 y) : (e + S * 2 ^ S) * S ≤ sub_fin_succ 6 (y + 3) := by
  have c6_norm_bound : S ≤ sub_fin_succ 6 y := tower_monotone_both_args_tower_function_monotonicity hS (by norm_num) le_rfl
  have h2 : 2 ^ S ≤ sub_fin_succ 6 y := two_pow_a_le_bound hS
  have h3 : S * 2 ^ S ≤ sub_fin_succ 6 (y + 1) := tower_succ2_bound_product c6_norm_bound h2 (by omega) (by omega)
  have h4 : e + S * 2 ^ S ≤ sub_fin_succ 6 (y + 2) := tower_succ_bound_sum he h3 (by omega) (by omega)
  exact tower_succ2_bound_product h4 c6_norm_bound (by omega) (by omega)

theorem log_bound_tower (hX : step_three g + threshold_power (g + 1) 2 = x) : Nat.log 2 (composite_bound_g_diophantine_height_bounds_5 g : ℕ) ≤ sub_fin_succ 6 (x + 13) := by
  have hC := nat_value_tower_bound hX
  have hg := (lower_bounds_on_x hX).2.1
  have alg_dep_matroid_closure := size_bound_for_iterated_operation hX (k := 4) (by norm_num)
  have ring_hom_row_transfer_2 := size_bound_for_iterated_operation hX (k := 5) (by norm_num)
  have hS0 : size (g + 1 + threshold_power (g + 1) 5) ≤ sub_fin_succ 5 (x + 7) :=
    tower_monotone_both_args_tower_function_monotonicity (unary_op_bound_B_pow_8 hX) (by norm_num) (by omega)
  have zeta_derivation : sub_fin_succ 4 (x + 2) ≤ sub_fin_succ 6 (x + 7) := tower_monotone_both_args_tower_function_monotonicity le_rfl (by norm_num) (by omega)
  apply log_two_le_exp
  rw [composite_bound_g_diophantine_height_bounds_5]
  refine (product_power_two_bound (g + 1) (sum_of_counting_terms_bound hC _) hC (sum_of_counting_terms_bound hC _) (sum_of_counting_terms_bound hC _)).trans
    (Nat.pow_le_pow_right (by norm_num) ?_)
  have bounded_rational_projection_from_linear_map := polynomial_tower_inequality zeta_derivation alg_dep_matroid_closure
  have bounded_height_and_index_main_implication := polynomial_tower_inequality zeta_derivation ring_hom_row_transfer_2
  have e0 := polynomial_tower_inequality zeta_derivation hS0
  have strong_kernel_prop : sub_fin_succ 4 (x + 2) * (g + 1) ≤ sub_fin_succ 6 (x + 8) :=
    tower_succ2_bound_product zeta_derivation (tower_le_implies_le_of_le (y := x) (by omega)) (by omega) (by omega)
  exact tower_succ_bound_sum (tower_succ_bound_sum (z := x + 12) bounded_rational_projection_from_linear_map (tower_succ_bound_sum (z := x + 11) strong_kernel_prop bounded_height_and_index_main_implication (by omega) (by omega))
    (by omega) (by omega)) e0 (by omega) (by omega)

theorem k_log_bound_by_lift (hX : step_three g + threshold_power (g + 1) 2 = x) :
    size (objective_function g + threshold_power (objective_function g) 3) + 2 * Nat.log 2 (composite_bound_g_diophantine_height_bounds_5 g : ℕ) + 4 ≤ sub_fin_succ 6 (x + 16) := by
  have reduction_coordinate_height_dichotomy := (lower_bounds_on_x hX).1
  have h1 : size (objective_function g + threshold_power (objective_function g) 3) ≤ sub_fin_succ 6 (x + 7) :=
    tower_monotone_both_args_tower_function_monotonicity (size_bound_for_iterated_operation hX (k := 3) (by norm_num)) (by norm_num) le_rfl
  have h2 : 2 * Nat.log 2 (composite_bound_g_diophantine_height_bounds_5 g : ℕ) ≤ sub_fin_succ 6 (x + 14) :=
    tower_succ2_bound_product (tower_le_implies_le_of_le (y := x) (by omega)) (log_bound_tower hX) (by omega) (by omega)
  have h3 := tower_succ_bound_sum h1 h2 (by omega : x + 7 + 1 ≤ x + 15) (by omega)
  exact tower_succ_bound_sum h3 (tower_le_implies_le_of_le (by omega) : 4 ≤ sub_fin_succ 6 x) (by omega) (by omega)

theorem power_bound_by_polynomial (hX : step_three g + threshold_power (g + 1) 2 = x) (n : ℕ) :
    2 ^ (log_adjusted_bound g n + 1) ≤ (n + 2) ^ sub_fin_succ 2 (x + 1) := by
  have h2 : 2 ≤ n + 2 := by omega
  have hl : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have linear_le_tower : 2 ^ (Nat.log 2 (n + 1) + 1 + 1) ≤ (n + 2) ^ 2 := by
    rw [pow_succ, pow_succ]
    nlinarith
  have hx : 2 ≤ x := by have := (lower_bounds_on_x hX).1; omega
  rw [log_adjusted_bound, equals_tower_two_x hX, Nat.add_assoc, pow_add]
  refine (Nat.mul_le_mul (two_pow_tower_bound h2 le_rfl) linear_le_tower).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (tower_succ_bound_sum (h := 1) le_rfl (tower_le_implies_le_of_le hx) le_rfl le_rfl)

theorem iterated_power_bound (hF : four_distinct_indices.growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) (hX : step_three g + threshold_power (g + 1) 2 = x) (n : ℕ) :
    10 ^ 15 * (nested_power_index (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] g (log_adjusted_bound g n) + 1) ^ 5 ≤ (n + 2) ^ sub_fin_succ 2 (x + 10) := by
  obtain ⟨reduction_coordinate_height_dichotomy, hg, -⟩ := lower_bounds_on_x hX
  obtain ⟨h_pow_le_3, hE⟩ := tower_two_x_lower_bound hX
  have hP : 2 ≤ n + 2 := by omega
  have hβ : 2 ^ log_adjusted_bound g n ≤ (n + 2) ^ sub_fin_succ 2 (x + 1) :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)).trans (power_bound_by_polynomial hX n)
  have hG := (hF 0).2.1 9 (2 ^ log_adjusted_bound g n)
  rw [nested_power_index]
  generalize 2 ^ log_adjusted_bound g n = B at hβ hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  generalize (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] B = F at hG ⊢
  have hT : ∀ {c : ℕ}, c ≤ x → c ≤ (n + 2) ^ sub_fin_succ 2 x := fun h => tower_bound_implies_power_bound hP (tower_le_implies_le_of_le h)
  have h1 : 0 + B + 2 ≤ (n + 2) ^ sub_fin_succ 2 (x + 2) := by
    rw [Nat.zero_add]
    exact tower_sum_bound (h := 1) hP hβ (hT (by omega)) (by omega) (by omega)
  have h2 : F ≤ (n + 2) ^ sub_fin_succ 2 (x + 3) := hG.trans (tower_power_bound_tower_power_bounds (h := 0) hP h1 hE (by omega) (by omega))
  have h3 : B * F ≤ (n + 2) ^ sub_fin_succ 2 (x + 4) := tower_product_bound_tower_power_bounds (h := 1) hP hβ h2 (by omega) (by omega)
  have h4 : 1 + B * F ≤ (n + 2) ^ sub_fin_succ 2 (x + 5) :=
    tower_sum_bound (h := 1) hP (hT (by omega)) h3 (by omega) (by omega)
  have h5 : B * (1 + B * F) ≤ (n + 2) ^ sub_fin_succ 2 (x + 6) := tower_product_bound_tower_power_bounds (h := 1) hP hβ h4 (by omega) (by omega)
  have a6_ne_zero : g + B * (1 + B * F) ≤ (n + 2) ^ sub_fin_succ 2 (x + 7) :=
    tower_sum_bound (h := 1) hP (hT (by omega)) h5 (by omega) (by omega)
  have h7 : g + B * (1 + B * F) + 1 ≤ (n + 2) ^ sub_fin_succ 2 (x + 8) :=
    tower_sum_bound (h := 1) hP a6_ne_zero (hT (by omega)) (by omega) (by omega)
  have z_sub_x_ne_zero : (g + B * (1 + B * F) + 1) ^ 5 ≤ (n + 2) ^ sub_fin_succ 2 (x + 9) :=
    tower_power_bound_tower_power_bounds (h := 0) hP h7 (tower_le_implies_le_of_le (by omega) : 5 ≤ sub_fin_succ 2 x) (by omega) (by omega)
  exact tower_product_bound_tower_power_bounds (h := 1) hP (tower_bound_implies_power_bound hP h_pow_le_3) z_sub_x_ne_zero (by omega) (by omega)

theorem g_lower_bound_cubic {a y : ℕ} (h : 3 * a + 20 ≤ y) : 10 ^ 4 * (a + 1) ^ 3 ≤ sub_fin_succ 1 y := by
  have h1 : a + 1 ≤ 2 ^ (a + 1) := Nat.lt_two_pow_self.le
  change 10 ^ 4 * (a + 1) ^ 3 ≤ 2 ^ y
  calc 10 ^ 4 * (a + 1) ^ 3 ≤ 2 ^ 14 * (2 ^ (a + 1)) ^ 3 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1 3)
    _ = 2 ^ (14 + (a + 1) * 3) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (by omega)

end tower_power_bounds

open tower_power_bounds in
theorem main_result_42 : diophantine_height_bounds_3.tower_power_bounds := by
  intro hF g n d c
  obtain ⟨x, hX⟩ : ∃ x, step_three g + threshold_power (g + 1) 2 = x := ⟨_, rfl⟩
  have hc : c ≤ sub_fin_succ 6 (x + 16) := k_log_bound_by_lift hX
  have hP : 2 ≤ n + 2 := by omega
  obtain ⟨reduction_coordinate_height_dichotomy, -, sieve_card_bound⟩ := lower_bounds_on_x hX
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ (n + 2) ^ sub_fin_succ 2 x := tower_bound_implies_power_bound hP (tower_one_is_at_least_one 1 x)
  refine ⟨?_, ?_, ?_⟩
  · have hA := iterated_power_bound hF hX n
    have hr := sieve_card_bound g le_rfl
    rw [auxiliary_bound_function, error_bound_a_j]
    generalize 10 ^ 15 * (nested_power_index (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] g (log_adjusted_bound g n) + 1) ^ 5 = A at hA ⊢
    have hB : sub_fin_succ 3 (x + 16) ≤ (n + 2) ^ sub_fin_succ 2 (x + 16) := two_pow_tower_bound hP le_rfl
    have hc3 : c ≤ sub_fin_succ 3 (sub_fin_succ 3 (x + 16)) := hc.trans_eq (tower_composition_tower_function_monotonicity 3 (x + 16) 3).symm
    have hs : A + sub_fin_succ 3 (x + 16) + 1 ≤ (n + 2) ^ sub_fin_succ 2 (x + 18) :=
      tower_sum_bound (h := 1) hP (tower_sum_bound (h := 1) (z := x + 17) hP hA hB (by omega) (by omega)) house_one_le_one_house_function_and_theta_polynomials
        (by omega) (by omega)
    have hx : x + 18 ≤ 10 ^ 11 * (g + 1) ^ 2 := by linarith
    calc sub_fin_succ 3 A + c ≤ sub_fin_succ 3 A + sub_fin_succ 3 (sub_fin_succ 3 (x + 16)) := Nat.add_le_add_left hc3 _
      _ ≤ sub_fin_succ 3 (A + sub_fin_succ 3 (x + 16) + 1) := tower_sum_subadditivity 2 _ _
      _ ≤ _ := tower_monotone_right 3 (hs.trans (Nat.pow_le_pow_right (by omega) (tower_monotone_right 2 hx)))
  · have hr := sieve_card_bound (g + d) (by omega)
    obtain ⟨y, hY⟩ : ∃ y, x + 3 * (g + d) + 20 = y := ⟨_, rfl⟩
    have hu : 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) ≤ sub_fin_succ 2 y := two_pow_a_le_bound (g_lower_bound_cubic (by omega))
    have hβ : 2 ^ (log_adjusted_bound g n + 1) ≤ (n + 2) ^ sub_fin_succ 2 (y + 1) :=
      (power_bound_by_polynomial hX n).trans (Nat.pow_le_pow_right (by omega) (tower_monotone_right 2 (by omega)))
    have hdc : (d + 1) * c ≤ sub_fin_succ 6 (y + 17) :=
      tower_succ2_bound_product (tower_le_implies_le_of_le (y := y) (by omega)) (hc.trans (tower_monotone_right 6 (show x + 16 ≤ y + 16 by omega)))
        (by omega) (by omega)
    have hB : sub_fin_succ 3 (y + 17) ≤ (n + 2) ^ sub_fin_succ 2 (y + 17) := two_pow_tower_bound hP le_rfl
    have one_mem_phi : 1 ≤ (n + 2) ^ sub_fin_succ 2 y := tower_bound_implies_power_bound hP (tower_one_is_at_least_one 1 y)
    have hy : y + 19 ≤ 10 ^ 11 * (g + d + 1) ^ 2 := by linarith
    rw [error_schedule_ab, error_bound_a_j]
    generalize 10 ^ 4 * (g + d + 1) ^ 3 = u at hu ⊢
    generalize log_adjusted_bound g n = β at hβ ⊢
    have hq : 2 ^ (2 ^ u * (β + 1)) ≤ (n + 2) ^ sub_fin_succ 2 (y + 2) := by
      rw [Nat.mul_comm (2 ^ u), pow_mul]
      exact tower_power_bound_tower_power_bounds (h := 0) hP hβ hu (by omega) (by omega)
    have hs : 2 ^ (2 ^ u * (β + 1)) + sub_fin_succ 3 (y + 17) + 1 ≤ (n + 2) ^ sub_fin_succ 2 (y + 19) :=
      tower_sum_bound (h := 1) hP (tower_sum_bound (h := 1) (z := y + 18) hP hq hB (by omega) (by omega)) one_mem_phi
        (by omega) (by omega)
    have e : sub_fin_succ 4 (2 ^ u * (β + 1)) = sub_fin_succ 3 (2 ^ (2 ^ u * (β + 1))) := (tower_composition_tower_function_monotonicity 1 _ 3).symm
    calc sub_fin_succ 4 (2 ^ u * (β + 1)) + (d + 1) * c
        ≤ sub_fin_succ 3 (2 ^ (2 ^ u * (β + 1))) + sub_fin_succ 3 (sub_fin_succ 3 (y + 17)) :=
          Nat.add_le_add e.le (hdc.trans_eq (tower_composition_tower_function_monotonicity 3 (y + 17) 3).symm)
      _ ≤ sub_fin_succ 3 (2 ^ (2 ^ u * (β + 1)) + sub_fin_succ 3 (y + 17) + 1) := tower_sum_subadditivity 2 _ _
      _ ≤ _ := tower_monotone_right 3 (hs.trans (Nat.pow_le_pow_right (by omega) (tower_monotone_right 2 hy)))
  · rw [error_bound_a_j, error_bound_g]
    obtain ⟨s, hs⟩ : ∃ s, (g + d + 1) ^ 2 = s := ⟨_, rfl⟩
    have hs1 : g + 1 ≤ s := by
      rw [← hs]
      exact le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    rw [hs]
    have hY : g + 1 ≤ sub_fin_succ 2 (10 ^ 11 * s) := tower_le_implies_le_of_le (by linarith)
    have hm : (g + 1) * sub_fin_succ 2 (10 ^ 11 * s) ≤ sub_fin_succ 2 (10 ^ 11 * s + 1) :=
      tower_succ2_bound_product (h := 0) hY le_rfl le_rfl le_rfl
    have morphism_evaluation_at_points : 10 ^ 11 * s + 1 ≤ 10 ^ 12 * s := by linarith
    have hg2 : g + 2 ≤ 2 ^ (g + 1) := Nat.lt_two_pow_self
    have h3 : (g + 2) ^ sub_fin_succ 2 (10 ^ 11 * s) ≤ sub_fin_succ 3 (10 ^ 12 * s) := by
      change _ ≤ 2 ^ sub_fin_succ 2 (10 ^ 12 * s)
      calc (g + 2) ^ sub_fin_succ 2 (10 ^ 11 * s) ≤ (2 ^ (g + 1)) ^ sub_fin_succ 2 (10 ^ 11 * s) := Nat.pow_le_pow_left hg2 _
        _ = 2 ^ ((g + 1) * sub_fin_succ 2 (10 ^ 11 * s)) := (pow_mul 2 (g + 1) _).symm
        _ ≤ 2 ^ sub_fin_succ 2 (10 ^ 12 * s) := Nat.pow_le_pow_right (by norm_num) (hm.trans (tower_monotone_right 2 morphism_evaluation_at_points))
    exact (tower_monotone_right 3 h3).trans_eq (tower_composition_tower_function_monotonicity 3 _ 3)

end bounded_height_framework.diophantine_height_bounds_3
