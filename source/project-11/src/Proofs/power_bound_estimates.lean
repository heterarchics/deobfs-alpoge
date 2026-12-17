import Proofs.weighted_sum_change_vars
import Proofs.power_two_error_bounds
import Proofs.monotone_height_lattice_bound

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework

section power_lift_condition
variable {X x z a b : ℕ}

private theorem nat_pow_product_bound (h : x ≤ X ^ a) (h' : z ≤ X ^ b) : x * z ≤ X ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add X a b).symm

private theorem le_pow_mul_le_pow_mul (h : x ≤ X ^ a) (k : ℕ) : x ^ k ≤ X ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul X a k).symm

private theorem le_pow_mono_exponent (hX : 2 ≤ X) (h : x ≤ X ^ a) (hab : a ≤ b) : x ≤ X ^ b :=
  h.trans (Nat.pow_le_pow_right (by omega) hab)

private theorem le_pow_sum_bound (hX : 2 ≤ X) (h : x ≤ X ^ a) (h' : z ≤ X ^ b) (hab : b ≤ a) :
    x + z ≤ X ^ (a + 1) := by
  have h₁ := le_pow_mono_exponent hX h' hab
  have h₂ : 2 * X ^ a ≤ X ^ (a + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hX
  omega

private theorem le_pow_succ_bound (hX : 2 ≤ X) (h : x ≤ X ^ a) : x + 1 ≤ X ^ (a + 1) :=
  le_pow_sum_bound hX h (b := 0) (by simp) (Nat.zero_le a)

private theorem le_two_pow_le_B_pow (hX : 2 ≤ X) (h : x ≤ 2 ^ a) : x ≤ X ^ a :=
  h.trans (Nat.pow_le_pow_left hX a)

end power_lift_condition

private theorem tower_degree_upper_bound (k : ℕ) : number_field_height_witt.combined_degree_bound_number_field_height_witt k ≤ (k + 2) ^ 23 := by
  have hX : 2 ≤ k + 2 := by omega
  have h₁ : k + 1 ≤ (k + 2) ^ 1 := by simp
  have h₂ : k + 2 ≤ (k + 2) ^ 1 := by simp
  have hR : number_field_height_witt.mixed_degree_bound_number_field_height_witt k k ≤ (k + 2) ^ 14 := by
    unfold number_field_height_witt.mixed_degree_bound_number_field_height_witt
    exact le_pow_mono_exponent hX (nat_pow_product_bound (nat_pow_product_bound
      (le_two_pow_le_B_pow hX (show 128 ≤ 2 ^ 7 by norm_num)) (le_pow_mul_le_pow_mul h₂ 2))
      (le_pow_mul_le_pow_mul h₂ 5))
      (by norm_num)
  have hN : number_field_height_witt.quintic_degree_bound_number_field_height_witt k ≤ (k + 2) ^ 9 := by
    unfold number_field_height_witt.quintic_degree_bound_number_field_height_witt
    exact le_pow_mono_exponent hX (nat_pow_product_bound (le_two_pow_le_B_pow hX (show 16 ≤ 2 ^ 4 by norm_num))
      (le_pow_mul_le_pow_mul h₂ 5)) (by norm_num)
  have hT : number_field_height_witt.cubic_degree_bound_number_field_height_witt k ≤ (k + 2) ^ 7 := by
    unfold number_field_height_witt.cubic_degree_bound_number_field_height_witt
    exact le_pow_mono_exponent hX (nat_pow_product_bound (le_two_pow_le_B_pow hX (show 16 ≤ 2 ^ 4 by norm_num))
      (le_pow_mul_le_pow_mul h₁ 3)) (by norm_num)
  have hS : number_field_height_witt.mixed_degree_bound_number_field_height_witt k k + number_field_height_witt.quintic_degree_bound_number_field_height_witt k +
      number_field_height_witt.cubic_degree_bound_number_field_height_witt k ≤ (k + 2) ^ 16 :=
    le_pow_sum_bound hX (le_pow_sum_bound hX hR hN (by norm_num)) hT (by norm_num)
  unfold number_field_height_witt.combined_degree_bound_number_field_height_witt
  exact le_pow_mono_exponent hX (nat_pow_product_bound (nat_pow_product_bound
    (le_two_pow_le_B_pow hX (show 32 ≤ 2 ^ 5 by norm_num)) (le_pow_mul_le_pow_mul h₁ 2)) hS) (by norm_num)

private theorem factorial_squared_bound {b v : ℕ} (boolean_component_weight : 2 ≤ v) (hb : b ≤ 30 * v ^ 5) :
    power_of_two_bounds_2.auxiliary_bound_param b ^ 2 ≤ 85 * v := by
  have h₁ : v ^ 5 ≤ 2 ^ (v * 5) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 5).trans_eq (pow_mul 2 v 5).symm
  have h₂ : 6 * b ≤ 2 ^ (8 + v * 5) := by
    rw [pow_add]
    have : 6 * b ≤ 256 * v ^ 5 := by omega
    exact this.trans (Nat.mul_le_mul_left _ h₁)
  have := power_of_two_bounds_2.log_bound_quadratic_inequality h₂
  omega

private theorem complex_bound_exponential {X v c n E : ℕ} (boolean_component_weight : 2 ≤ v) (hv_le_x : v ≤ X)
    (hc : c ≤ 30 * v ^ 4) (hn : n ≤ v) (hE : E ≤ X ^ (3136 * v)) :
    power_of_two_bounds_2.error_bound_expression_power_of_two_bounds c n E ≤ X ^ (400000 * v ^ 8) := by
  have hX : 2 ≤ X := boolean_component_weight.trans hv_le_x
  have derivation_valuation_transfer_from_hypotheses : c * n ≤ 30 * v ^ 5 :=
    (Nat.mul_le_mul hc hn).trans_eq (by ring)
  have hd := factorial_squared_bound boolean_component_weight derivation_valuation_transfer_from_hypotheses
  have hl : Nat.log 2 n + 2 ≤ 2 * v := by have := Nat.log_le_self 2 n; omega
  have e₁ : c * (Nat.log 2 n + 2) * n ^ 2 * power_of_two_bounds_2.auxiliary_bound_param (c * n) ^ 2 ≤ 5100 * v ^ 8 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc hl) (Nat.pow_le_pow_left hn 2)) hd).trans_eq
      (by ring)
  have v_le_x : v ≤ X ^ 1 := by simpa using hv_le_x
  have h_n_le_x : n ≤ X ^ 1 := by simpa using hn.trans hv_le_x
  have h₁ : 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * power_of_two_bounds_2.auxiliary_bound_param (c * n) ^ 2) ≤
      X ^ (2 + 5100 * v ^ 8) :=
    nat_pow_product_bound (le_two_pow_le_B_pow hX (show 4 ≤ 2 ^ 2 by norm_num))
      (le_two_pow_le_B_pow hX (Nat.pow_le_pow_right two_pos e₁))
  have hd' : power_of_two_bounds_2.auxiliary_bound_param (c * n) ^ 2 ≤ X ^ (7 + 1) :=
    hd.trans (nat_pow_product_bound (le_two_pow_le_B_pow hX (show 85 ≤ 2 ^ 7 by norm_num)) v_le_x)
  have h_v_pow_le_x_pow : v ^ 5 ≤ X ^ (1 * 5) := le_pow_mul_le_pow_mul v_le_x 5
  have h_c_n_le_pow : c * n ≤ X ^ (5 + 1 * 5) :=
    derivation_valuation_transfer_from_hypotheses.trans (nat_pow_product_bound (le_two_pow_le_B_pow hX (show 30 ≤ 2 ^ 5 by norm_num)) h_v_pow_le_x_pow)
  have h₂ : 128 * n ^ 3 * power_of_two_bounds_2.auxiliary_bound_param (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4 ≤
      X ^ (12600 * v) :=
    le_pow_mono_exponent hX (nat_pow_product_bound (nat_pow_product_bound (nat_pow_product_bound (nat_pow_product_bound
      (le_two_pow_le_B_pow hX (show 128 ≤ 2 ^ 7 by norm_num)) (le_pow_mul_le_pow_mul h_n_le_x 3)) hd')
      (le_pow_mul_le_pow_mul h_c_n_le_pow 4)) (le_pow_mul_le_pow_mul hE 4)) (by omega)
  have e₂ : 12600 * v * (c * n) ≤ 378000 * v ^ 6 :=
    (Nat.mul_le_mul_left _ derivation_valuation_transfer_from_hypotheses).trans_eq (by ring)
  have h₃ := le_pow_mono_exponent hX (le_pow_mul_le_pow_mul h₂ (c * n)) e₂
  have h_pow_le_5 : v ^ 6 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_one_le_pow_5 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  unfold power_of_two_bounds_2.error_bound_expression_power_of_two_bounds
  exact le_pow_mono_exponent hX (nat_pow_product_bound h₁ h₃) (by omega)

private theorem binomial_coefficient_bound_witt_vector_approximation_2 {X v n m : ℕ} (boolean_component_weight : 2 ≤ v) (hv_le_x : v ≤ X) (hn : n ≤ v)
    (hm : m ≤ X ^ (1000000 * v ^ 8)) :
    power_of_two_bounds_2.exponential_growth_bound_power_of_two_bounds n m ≤ X ^ (816200000000000 * v ^ 9) := by
  have hX : 2 ≤ X := boolean_component_weight.trans hv_le_x
  have h_pow_le_pow_4 : v ^ 2 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_one_le_pow_5 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hn2 : n ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left hn 2
  have h₁ : (100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2) ≤ X ^ (700000000 * v ^ 8) :=
    le_pow_mono_exponent hX (nat_pow_product_bound (le_pow_mul_le_pow_mul (nat_pow_product_bound
      (le_two_pow_le_B_pow hX (show 100 ≤ 2 ^ 7 by norm_num)) (le_pow_mul_le_pow_mul hm 3)) 200)
      (le_pow_mul_le_pow_mul (le_two_pow_le_B_pow hX (show 3 ≤ 2 ^ 2 by norm_num)) _)) (by omega)
  have ho : E.main_result_estimates.exponent_bound_function_definition n * 530 ≤ 1166000 * v := by
    unfold E.main_result_estimates.exponent_bound_function_definition threshold_M_n
    omega
  have e : 700000000 * v ^ 8 * (E.main_result_estimates.exponent_bound_function_definition n * 530) ≤ 816200000000000 * v ^ 9 :=
    (Nat.mul_le_mul_left _ ho).trans_eq (by ring)
  unfold power_of_two_bounds_2.exponential_growth_bound_power_of_two_bounds
  exact le_pow_mono_exponent hX (le_pow_mul_le_pow_mul h₁ _) e

private theorem composite_bound_inequality {y s n k : ℕ} (hs : s ≤ y) (hn : n ≤ y) (hyk : y ≤ k) :
    (power_of_two_bounds_2.lifted_function_power_of_two_bounds power_of_two_bounds_2.exponential_growth_bound_power_of_two_bounds (y ^ 2 + 1) s n (number_field_height_witt.combined_degree_bound_number_field_height_witt
        k) + 1) * number_field_height_witt.combined_degree_bound_number_field_height_witt k ≤
      (k + 2) ^ (y + 2) ^ 100 := by
  set X := k + 2 with h_ratio_quantity_eq
  set v := y + 2 with v_def_x
  have hX : 2 ≤ X := by omega
  have boolean_component_weight : 2 ≤ v := by omega
  have hv_le_x : v ≤ X := by omega
  have hK := tower_degree_upper_bound k
  rw [← h_ratio_quantity_eq] at hK
  have le_self_pow_six : v ≤ v ^ 6 := Nat.le_self_pow (by norm_num) v
  have v_pow_le_v_pow : v ^ 6 ≤ v ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_pow_le_5 : v ^ 6 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_one_le_pow_5 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  have v_pow8_le_pow9 : v ^ 8 ≤ v ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_one_le_pow_2 : 1 ≤ v ^ 9 := Nat.one_le_pow _ _ (by omega)
  have hA : (4 * s + 2) * (y ^ 2 + 1) ≤ 6 * v ^ 3 :=
    (Nat.mul_le_mul (show 4 * s + 2 ≤ 6 * v by omega)
      (show y ^ 2 + 1 ≤ v ^ 2 by nlinarith)).trans_eq
      (by ring)
  have hc : (2 * s + 3) * ((4 * s + 2) * (y ^ 2 + 1)) ≤ 30 * v ^ 4 :=
    (Nat.mul_le_mul (show 2 * s + 3 ≤ 5 * v by omega) hA).trans_eq (by ring)
  have hk₁ : 1000 * number_field_height_witt.combined_degree_bound_number_field_height_witt k ^ 8 ≤ X ^ (10 + 23 * 8) :=
    nat_pow_product_bound (le_two_pow_le_B_pow hX (show 1000 ≤ 2 ^ 10 by norm_num)) (le_pow_mul_le_pow_mul hK 8)
  have hY : 2 * (1000 * number_field_height_witt.combined_degree_bound_number_field_height_witt k ^ 8) + 2 ≤ X ^ 196 :=
    le_pow_mono_exponent hX (le_pow_sum_bound hX (nat_pow_product_bound (show 2 ≤ X ^ 1 by simpa using hX) hk₁)
      (show 2 ≤ X ^ 1 by simpa using hX) (by norm_num)) (by norm_num)
  set k₁ := 1000 * number_field_height_witt.combined_degree_bound_number_field_height_witt k ^ 8 with h_k1_def
  set a₁ := (4 * s + 2) * (y ^ 2 + 1) with a1_def
  have eT : 196 * ((4 * s + 14) * ((2 * s + 3) * a₁ * n) + 10 * (s + 2)) ≤ 109760 * v ^ 6 := by
    have : (4 * s + 14) * ((2 * s + 3) * a₁ * n) ≤ 540 * v ^ 6 :=
      (Nat.mul_le_mul (show 4 * s + 14 ≤ 18 * v by omega) (Nat.mul_le_mul (Nat.mul_le_mul
        (show 2 * s + 3 ≤ 5 * v by omega) hA) (show n ≤ v by omega))).trans_eq (by ring)
    omega
  have hT : adelic_transcendence_setup.bounding_function_s a₁ s n k₁ ≤ X ^ (109760 * v ^
      6) := by
    unfold adelic_transcendence_setup.bounding_function_s
    exact le_pow_mono_exponent hX (le_pow_mul_le_pow_mul hY _) eT
  have hE : power_of_two_bounds_2.power_bound_expression s k₁ ≤ X ^ (3136 * v) := by
    unfold power_of_two_bounds_2.power_bound_expression
    exact le_pow_mono_exponent hX (le_pow_mul_le_pow_mul hY _) (by omega)
  have hD := complex_bound_exponential (n := n) boolean_component_weight hv_le_x hc (by omega) hE
  have hm : (adelic_transcendence_setup.bounding_function_s a₁ s n k₁ + 1) *
      power_of_two_bounds_2.error_bound_expression_power_of_two_bounds ((2 * s + 3) * a₁) n (power_of_two_bounds_2.power_bound_expression s k₁) ^ 2 ≤
      X ^ (1000000 * v ^ 8) :=
    le_pow_mono_exponent hX (nat_pow_product_bound (le_pow_succ_bound hX hT) (le_pow_mul_le_pow_mul hD 2)) (by omega)
  have hL := binomial_coefficient_bound_witt_vector_approximation_2 (n := n) boolean_component_weight hv_le_x (by omega) hm
  have hloc : power_of_two_bounds_2.composite_function_argument (power_of_two_bounds_2.scaled_argument_function power_of_two_bounds_2.exponential_growth_bound_power_of_two_bounds) a₁ s n k₁ ≤
      X ^ (817000000000000 * v ^ 9) := by
    unfold power_of_two_bounds_2.composite_function_argument power_of_two_bounds_2.scaled_argument_function
    exact le_pow_mono_exponent hX (nat_pow_product_bound (le_pow_succ_bound hX hL) hT) (by omega)
  have hB : power_of_two_bounds_2.lifted_function_power_of_two_bounds power_of_two_bounds_2.exponential_growth_bound_power_of_two_bounds (y ^ 2 + 1) s n
      (number_field_height_witt.combined_degree_bound_number_field_height_witt k) ≤
      X ^ (1636000000000000 * v ^ 9) := by
    change (10 ^ 4 * number_field_height_witt.combined_degree_bound_number_field_height_witt k ^ 8 *
      (power_of_two_bounds_2.composite_function_argument (power_of_two_bounds_2.scaled_argument_function power_of_two_bounds_2.exponential_growth_bound_power_of_two_bounds) a₁ s n k₁ + 1)) ^ 2 ≤ _
    exact le_pow_mono_exponent hX (le_pow_mul_le_pow_mul (nat_pow_product_bound (nat_pow_product_bound
      (le_two_pow_le_B_pow hX (show 10 ^ 4 ≤ 2 ^ 14 by norm_num)) (le_pow_mul_le_pow_mul hK 8))
      (le_pow_succ_bound hX hloc)) 2) (by omega)
  have hfin : 2 ^ 51 * v ^ 9 ≤ v ^ 100 :=
    calc 2 ^ 51 * v ^ 9 ≤ v ^ 91 * v ^ 9 := Nat.mul_le_mul_right _
          ((Nat.pow_le_pow_left boolean_component_weight 51).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
      _ = v ^ 100 := by ring
  norm_num at hfin
  exact le_pow_mono_exponent hX (nat_pow_product_bound (le_pow_succ_bound hX hB) hK) (by omega)

private theorem iterate_le_under_growth_condition {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : b ≤ G b := by
  have h : b ≤ tower_growth_function_number_field_approximation_and_witt_vectors a b := by
    unfold tower_growth_function_number_field_approximation_and_witt_vectors
    exact (show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)
  exact h.trans (hG.2 b)

private theorem iterate_domination_number_field_approximation_and_witt_vectors {G : ℕ → ℕ} (h : ∀ b, b ≤ G b) : ∀ m b, b ≤ G^[m] b
  | 0, _ => le_rfl
  | m + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (iterate_domination_number_field_approximation_and_witt_vectors h m b).trans (h _)

private theorem exponential_bound_via_relation {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') (y : ℕ) :
    (y + 2) ^ 100 ≤ G' y := by
  have h₁ : (y + 2) ^ 100 ≤ tower_growth_function_number_field_approximation_and_witt_vectors a y := by
    unfold tower_growth_function_number_field_approximation_and_witt_vectors
    exact (Nat.pow_le_pow_left (show y + 2 ≤ a + y + 2 by omega) 100).trans
      (Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)))
  have h₂ : G y ≤ G^[9] y := by
    rw [Function.iterate_succ_apply]
    exact iterate_domination_number_field_approximation_and_witt_vectors (iterate_le_under_growth_condition h.1) 8 _
  exact h₁.trans ((h.1.2 y).trans (h₂.trans (h.2 y)))

private theorem quadratic_le_tower_degree {y k : ℕ} (hyk : y ≤ k) : y ^ 2 + 1 ≤
    number_field_height_witt.combined_degree_bound_number_field_height_witt k := by
  have hS : 1 ≤ number_field_height_witt.mixed_degree_bound_number_field_height_witt k k + number_field_height_witt.quintic_degree_bound_number_field_height_witt k +
      number_field_height_witt.cubic_degree_bound_number_field_height_witt k := by
    have : 0 < number_field_height_witt.cubic_degree_bound_number_field_height_witt k :=
        by unfold number_field_height_witt.cubic_degree_bound_number_field_height_witt; positivity
    omega
  have h : (k + 1) ^ 2 ≤ number_field_height_witt.combined_degree_bound_number_field_height_witt k := by
    unfold number_field_height_witt.combined_degree_bound_number_field_height_witt
    calc (k + 1) ^ 2 = 1 * (k + 1) ^ 2 * 1 := by ring
      _ ≤ 32 * (k + 1) ^ 2 * (number_field_height_witt.mixed_degree_bound_number_field_height_witt     k k +
          number_field_height_witt.quintic_degree_bound_number_field_height_witt k + number_field_height_witt.cubic_degree_bound_number_field_height_witt     k) := by
            gcongr; omega
  exact le_trans (by nlinarith) h

theorem main_result_11 : conditional_implication_chain_prop := by
  unfold conditional_implication_chain_prop induction_scheme_wrapper_number_field_approximation_and_witt_vectors base_case_property_def
  intro formally_smooth_or_vanishing_implies_prime_property pass a G G' step d ι κ _ _ n s y k hy hyk hn
  have hι : Fintype.card ι ≤ y := by omega
  have hκ : Fintype.card κ ≤ y := by omega
  have hd : d ≤ y := by omega
  have hny : n ≤ y := by omega
  have hs : s ≤ y := by omega
  have h_log_le_sub_one_2 : k ≤ number_field_height_witt.combined_degree_bound_number_field_height_witt k := (Nat.le_self_pow
      (by norm_num) k).trans (number_field_height_witt.k_squared_le_combined_bound k)
  have hA := quadratic_le_tower_degree hyk
  have H_product_rule : ∀ {α : Type} [Fintype α], Fintype.card α ≤ y →
      Fintype.card (α × Fin d) ≤ y ^ 2 + 1 := fun {α} _ h => by
    rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul h hd]
  have hC := formally_smooth_or_vanishing_implies_prime_property (ι × Fin d) (κ × Fin d) Unit n s (y ^ 2 + 1)
      (number_field_height_witt.combined_degree_bound_number_field_height_witt k) (H_product_rule hι) (H_product_rule hκ)
    (by rw [Fintype.card_unit]; omega) (by omega) hA hn (hny.trans (hyk.trans h_log_le_sub_one_2))
    (hs.trans (hyk.trans h_log_le_sub_one_2))
  have hO := pass.2 d ι κ n s k _ _ (hι.trans hyk) (hκ.trans hyk) (hd.trans hyk) hn (hny.trans hyk)
    (hs.trans hyk) hC
  have hB := (composite_bound_inequality hs hny hyk).trans
    (Nat.pow_le_pow_right (by omega) (exponential_bound_via_relation step y))
  have pos : 0 < number_field_height_witt.combined_degree_bound_number_field_height_witt k := by
    unfold number_field_height_witt.combined_degree_bound_number_field_height_witt number_field_height_witt.quintic_degree_bound_number_field_height_witt
    positivity
  exact polynomial_system_degree_bounds.monotone_height_and_lattice_definitions_2 hO
    ((Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ pos).trans hB)) hB

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
