import Proofs.degree_bound_composition
import Proofs.cramer_degree_bounds
import Proofs.power_of_two_bounds_2
import Proofs.tower_function_bounds

namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open power_of_two_bounds_2 E.hydra_growth_complexity_bounds

section power_lift_condition
variable {x y a b : ℕ}
private theorem mul_pow_two_le (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem pow_pow_two_le (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem le_pow_two_mono (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem add_le_pow_two_succ (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := le_pow_two_mono h' hab
  rw [pow_succ]
  omega
private theorem succ_le_pow_two_succ_power_of_two_bounds (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) :=
  add_le_pow_two_succ h (b := 0) le_rfl (Nat.zero_le a)
private theorem add_le_two_pow_add (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x + y ≤ 2 ^ (a + b + 1) :=
  add_le_pow_two_succ (le_pow_two_mono h (Nat.le_add_right a b)) h' (Nat.le_add_left b a)
end power_lift_condition

private theorem nat_le_two_pow_power_of_two_bounds (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

def log_bound_param (N q d t u : ℕ) : ℕ :=
  3 * (Nat.log 2 (scaled_offset N q t) + Nat.log 2 (q + 1) + Nat.log 2 (d + 1) + Nat.log 2 (u + 1)) + 64

def two_pow_cbrt_bound (N q : ℕ) : ℕ := 2 ^ (Nat.log 2 (N ^ 2 * (q + 1)) / 3 + 1)

def scaled_volume_bound (N q d t u : ℕ) : ℕ := 1024 * (log_bound_param N q d t u * (d + 1)) * two_pow_cbrt_bound N q

def height_bound_witt_vector_filtration_2 (N q d t u : ℕ) : ℕ := 2 ^ 86 * (scaled_volume_bound N q d t u ^ 7 * (squared_base_times_linear_param N q t + 1) ^ 3)

structure size_constraints (N q d t u z : ℕ) : Prop where
  cubic_growth_dominance : 64 ≤ z
  bound_inequality : N ≤ squared_base_times_linear_param N q t + 1
  lattice_norm_exp_bound : N ≤ 2 ^ z
  q_satisfies_indexed_norm_entropy_fiber_3 : q ≤ 2 ^ z
  degree_index_bound : d + 1 ≤ 2 ^ z
  neighborhood_ordering_transitivity : t ≤ 2 ^ z
  U_bound_by : u ≤ 2 ^ z
  l_le : scaled_offset N q t ≤ 2 ^ z
  infl_s_le_iterate : offset_bound_height_and_lattice_definitions N q ≤ 2 ^ z
  r_le : linear_in_derived_param N q t ≤ 2 ^ (2 * z)
  order : squared_base_times_linear_param N q t + 1 ≤ 2 ^ (2 * z)
  types : q_times_N N q t ≤ 2 ^ (2 * z)

variable {N q d t u z P : ℕ}

theorem order_factorization (hN : 1 ≤ N) : squared_base_times_linear_param N q t + 1 = base_dim_64 N t ^ 2 * (2 * log_bound_height_and_lattice_definitions N q) :=
  Nat.sub_add_cancel (Nat.mul_pos (by unfold base_dim_64; positivity) (by unfold log_bound_height_and_lattice_definitions; omega))

theorem size_constraints_satisfied (hN : 1 ≤ N) : size_constraints N q d t u (log_bound_param N q d t u) := by
  have log : ∀ x, x ≤ 2 ^ (Nat.log 2 x + 1) := fun x => (Nat.lt_pow_succ_log_self one_lt_two x).le
  have hs : log_bound_height_and_lattice_definitions N q + 4 ≤ offset_bound_height_and_lattice_definitions N q := by unfold offset_bound_height_and_lattice_definitions; omega
  have hX : base_dim_64 N t ≤ scaled_offset N q t := Nat.mul_le_mul_right _ (by nlinarith)
  have X₁ : 64 * N ≤ base_dim_64 N t := Nat.le_mul_of_pos_right _ t.succ_pos
  have X₂ : t + 1 ≤ base_dim_64 N t := Nat.le_mul_of_pos_left _ (by omega)
  have sl : 16 * offset_bound_height_and_lattice_definitions N q ≤ scaled_offset N q t := le_trans (by nlinarith)
      (Nat.le_mul_of_pos_right _ t.succ_pos)
  have hl := log (scaled_offset N q t)
  have hq := (Nat.le_succ q).trans (log (q + 1))
  have hm := (order_factorization (q := q) (t := t) hN).trans_le
    (mul_pow_two_le (pow_pow_two_le (hX.trans hl) 2) ((show 2 * log_bound_height_and_lattice_definitions N q ≤ _ by omega).trans hl))
  have hr : linear_in_derived_param N q t ≤ base_dim_64 N t * (squared_base_times_linear_param N q t + 1) := by
    rw [linear_in_derived_param, base_dim_64, mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hN' : N ≤ _ := (show N ≤ scaled_offset N q t by omega).trans hl
  unfold log_bound_param
  refine ⟨by omega, ?_, le_pow_two_mono hN' (by omega), le_pow_two_mono hq (by omega), le_pow_two_mono (log _) (by omega),
    le_pow_two_mono ((show t ≤ _ by omega).trans hl) (by omega),
        le_pow_two_mono (Nat.le_of_succ_le (log (u + 1))) (by omega),
    le_pow_two_mono hl (by omega), le_pow_two_mono ((show offset_bound_height_and_lattice_definitions N q ≤ _ by omega).trans hl) (by omega),
    le_pow_two_mono (hr.trans (mul_pow_two_le (hX.trans hl) hm)) (by omega), le_pow_two_mono hm (by omega),
        le_pow_two_mono (mul_pow_two_le hq hN') (by omega)⟩
  rw [order_factorization hN]
  exact (((show N ≤ _ by omega).trans X₁).trans (Nat.le_self_pow two_ne_zero _)).trans
    (Nat.le_mul_of_pos_right _ (by unfold log_bound_height_and_lattice_definitions; omega))

theorem iterated_bound_witt_vector_filtration_2 {V : ℕ} (hV : composite_bound_function_witt_vector_filtration_2 N q d t + 2 + energy_coefficient N q d t u ≤ V) :
    ∀ j, recursive_sequence_bound_witt_vector_filtration_2 N q d t u j + V ≤ (4 * (d + 1)) ^ j * V
  | 0 => by simp [recursive_sequence_bound_witt_vector_filtration_2]
  | 1 => by
    have := Nat.mul_le_mul_left d (show composite_bound_function_witt_vector_filtration_2 N q d t ≤ V by omega)
    rw [recursive_sequence_bound_witt_vector_filtration_2]
    nlinarith [Nat.zero_le (d * V)]
  | j + 2 => by
    have ih := Nat.mul_le_mul_left (4 * (d + 1)) (iterated_bound_witt_vector_filtration_2 hV (j + 1))
    have := Nat.mul_le_mul (Nat.sub_le d 1) (show 4 * (recursive_sequence_bound_witt_vector_filtration_2 N q d t u (j + 1) + composite_bound_function_witt_vector_filtration_2 N q d t) + 2 +
        energy_coefficient N q d t u ≤
      4 * (recursive_sequence_bound_witt_vector_filtration_2 N q d t u (j + 1) + V) by omega)
    rw [recursive_sequence_bound_witt_vector_filtration_2, pow_succ', mul_assoc]
    nlinarith

theorem size_constraints.sequence_selector_def (h : size_constraints N q d t u z) (hP : 1024 * (z * (d + 1)) ≤ P) :
    grand_bound_to_the_eight N q d t u ≤ 2 ^ (2 ^ 9 * (P * (squared_base_times_linear_param N q t + 1))) ∧ five_argument_degree_bound N q d t u ≤
        2 ^ (P * (squared_base_times_linear_param N q t + 1)) := by
  obtain ⟨hz, mem_adjoin_inverse_eval, hN, hq, hd', ht, hu, hl, hs, hr, hm', hy⟩ := h
  have hd := (Nat.le_succ d).trans hd'
  have hm := (Nat.le_succ _).trans hm'
  have P₂ : z ≤ z * (d + 1) := Nat.le_mul_of_pos_right z d.succ_pos
  have ha : quadratic_form_height_and_lattice_definitions N q d t ≤ 2 ^ (6 * z) := le_pow_two_mono
    (add_le_two_pow_add (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 2) hd) (pow_pow_two_le hN 2)) (add_le_two_pow_add hl hs)) (nat_le_two_pow_power_of_two_bounds 1))
        (by omega)
  have hT : cubic_expansion_param N q d t ≤ 2 ^ (13 * z) := le_pow_two_mono
    (add_le_two_pow_add (add_le_two_pow_add (mul_pow_two_le (mul_pow_two_le (add_le_two_pow_add (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 4) hm) (nat_le_two_pow_power_of_two_bounds 4))
        (add_le_two_pow_add hm (nat_le_two_pow_power_of_two_bounds 1))) (add_le_two_pow_add hr
    (nat_le_two_pow_power_of_two_bounds 1))) (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 8) ha)) (nat_le_two_pow_power_of_two_bounds 5)) (by omega)
  have he : scaled_product_param N q d t ≤ 2 ^ (7 * z) := le_pow_two_mono
    (mul_pow_two_le hd (add_le_two_pow_add (mul_pow_two_le (mul_pow_two_le (add_le_two_pow_add hm (nat_le_two_pow_power_of_two_bounds 1)) hN) (add_le_two_pow_add hl hs)) (nat_le_two_pow_power_of_two_bounds 1)))
        (by omega)
  have hg : count_times_N_times_f N q t ≤ 2 ^ (4 * z) := le_pow_two_mono
    (mul_pow_two_le (mul_pow_two_le hl hN) hr) (by omega)
  generalize hn : squared_base_times_linear_param N q t + 1 = n at mem_adjoin_inverse_eval ⊢
  have n₁ : z ≤ z * n := Nat.le_mul_of_pos_right z (by omega)
  have n₂ : z * n * 1024 ≤ P * n := (Nat.mul_right_comm _ _ _).trans_le
      (Nat.mul_le_mul_right n (by omega))
  have n₃ : P ≤ P * n := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_⟩
  swap
  · have hw : N.factorial ≤ 2 ^ (z * n) := le_pow_two_mono ((Nat.factorial_le_pow N).trans (pow_pow_two_le hN N))
        (Nat.mul_le_mul_left z mem_adjoin_inverse_eval)
    exact le_pow_two_mono
      (mul_pow_two_le (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add hg hr) (mul_pow_two_le he hd)) hd) (nat_le_two_pow_power_of_two_bounds 4))
          (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add
      (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 8) (add_le_two_pow_add hN (nat_le_two_pow_power_of_two_bounds 1))) (add_le_two_pow_add he (nat_le_two_pow_power_of_two_bounds 1)))
          (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add
      (add_le_two_pow_add (add_le_two_pow_add (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 16) (pow_pow_two_le (add_le_two_pow_add hd (nat_le_two_pow_power_of_two_bounds 1)) 2))
          (mul_pow_two_le (add_le_two_pow_add hd (nat_le_two_pow_power_of_two_bounds 1))
      (pow_pow_two_le hN 2))) (mul_pow_two_le (add_le_two_pow_add hd (nat_le_two_pow_power_of_two_bounds 1)) hN)) (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 2) hN)) hd)
          (nat_le_two_pow_power_of_two_bounds 3))) (add_le_two_pow_add
      (add_le_two_pow_add (mul_pow_two_le (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 16) (pow_pow_two_le (add_le_two_pow_add hd (nat_le_two_pow_power_of_two_bounds 1)) 2))
          (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add
      (add_le_two_pow_add (add_le_two_pow_add (nat_le_two_pow_power_of_two_bounds 2) (mul_pow_two_le hy hd)) (mul_pow_two_le (mul_pow_two_le (add_le_two_pow_add hd (nat_le_two_pow_power_of_two_bounds 2)) hg) hy))
          (mul_pow_two_le (mul_pow_two_le
      hg hy) hd)) hy) (mul_pow_two_le (mul_pow_two_le hr hy) hd)) (mul_pow_two_le hr hd))) hN) (nat_le_two_pow_power_of_two_bounds 1)))
          (add_le_two_pow_add (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 2) hw)
      (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 64) (pow_pow_two_le (add_le_two_pow_add hd (nat_le_two_pow_power_of_two_bounds 1)) 3))
          (add_le_two_pow_add hu (nat_le_two_pow_power_of_two_bounds 1))) hN)))
      (nat_le_two_pow_power_of_two_bounds 1))) (by omega)
  have hD : triple_product_param N q d t ≤ 2 ^ (17 * z) := le_pow_two_mono
    (mul_pow_two_le (mul_pow_two_le hN (add_le_two_pow_add hl hs)) hT) (by omega)
  have hw : (triple_product_param N q d t + 2 * squared_base_times_linear_param N q t + 4) ^ (4 * squared_base_times_linear_param N q t + 2) ≤ 2 ^ (80 * (z * n)) :=
    le_pow_two_mono (pow_pow_two_le (le_pow_two_mono (b := 20 * z) (add_le_two_pow_add (add_le_two_pow_add hD (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 2) hm)) (nat_le_two_pow_power_of_two_bounds 4))
        (by omega)) _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4 * n by omega)).trans_eq (by ring))
  have hκ : composite_bound_function_witt_vector_filtration_2 N q d t ≤ 2 ^ (100 * (z * n)) := le_pow_two_mono
    (add_le_two_pow_add hw (mul_pow_two_le (add_le_two_pow_add hm (nat_le_two_pow_power_of_two_bounds 1)) hD)) (by omega)
  have hc : energy_coefficient N q d t u ≤ 2 ^ (150 * (z * n)) := le_pow_two_mono
    (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le hd hN) (add_le_two_pow_add hu (nat_le_two_pow_power_of_two_bounds 1)))
        (add_le_two_pow_add (add_le_two_pow_add (mul_pow_two_le (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 2) hT) (add_le_two_pow_add
    (mul_pow_two_le (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 2) ha) he) (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 2) ha))) hT)
        (mul_pow_two_le (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 2) hκ) hN))) (by
    omega)
  have hE : recursive_sequence_bound_witt_vector_filtration_2 N q d t u (d + 1) ≤ 2 ^ (3 * (P * n)) := by
    have e : (2 + z) * (d + 1) ≤ 2 * (z * (d + 1)) :=
        (Nat.mul_le_mul_right _ (show _ ≤ 2 * z by omega)).trans_eq (by ring)
    exact le_pow_two_mono (((Nat.le_add_right _ _).trans (iterated_bound_witt_vector_filtration_2 le_rfl (d + 1))).trans (mul_pow_two_le (pow_pow_two_le
      (mul_pow_two_le (show 4 ≤ 2 ^ 2 by norm_num) hd') _) (add_le_two_pow_add (add_le_two_pow_add hκ (nat_le_two_pow_power_of_two_bounds 2)) hc))) (by omega)
  have h_k_exists := (monotone_witt_vector_filtration_2 N q d t u (Nat.le_succ d)).trans hE
  have hG : step_increment_witt_vector_filtration_2 N q d t u (d + 1) ≤ 2 ^ (4 * (P * n)) := le_pow_two_mono
    (add_le_two_pow_add (add_le_two_pow_add (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 4) (add_le_two_pow_add h_k_exists hκ)) (nat_le_two_pow_power_of_two_bounds 2)) hc) (by omega)
  replace hw : composite_bound_expression_witt_vector_filtration_2 N q d t ≤ 2 ^ (30 * z) := le_pow_two_mono
    (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add (mul_pow_two_le (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 4) ha) he) (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 4) ha))
        (mul_pow_two_le (mul_pow_two_le hg
    hy) (add_le_two_pow_add (mul_pow_two_le (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 8) hd) hN) (nat_le_two_pow_power_of_two_bounds 8)))) (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 4) hN))
        (nat_le_two_pow_power_of_two_bounds 4)) (by omega)
  exact le_pow_two_mono
    (pow_pow_two_le (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add
        (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add
    (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add (add_le_two_pow_add hN hq) hd) ht) hu) hm) hr) ha) hT) he) hg) hD) hκ) hc)
        hE) hG) hw) hy)
    (nat_le_two_pow_power_of_two_bounds 10)) 8) (by omega)

theorem scaled_volume_lower_bound_witt_vector_filtration_2 : 1024 * (log_bound_param N q d t u * (d + 1)) ≤ scaled_volume_bound N q d t u :=
  Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem plus_two_bounded_by_l (hN : 1 ≤ N) : Fintype.card (index_type_injections N q d) * d ≤ 2 ^ 15 * scaled_volume_bound N q d t u ^ 3 := by
  have e : Fintype.card (index_type_injections N q d) ≤ 16 * (N ^ 2 * (q + 1)) * (d + 1) := by
    have h₁ : N * (N - 1) ≤ N ^ 2 := sq N ▸ Nat.mul_le_mul_left N (Nat.sub_le N 1)
    have h₂ : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm (N - 1) N]
    nlinarith [Nat.mul_le_mul_left d h₁, Nat.mul_le_mul_left q h₁, Nat.mul_le_mul_left q h₂,
      Nat.mul_le_mul_left d (hN.trans h₂), Nat.mul_le_mul_left q (hN.trans h₂),
          Nat.zero_le (N ^ 2 * q * d)]
  have c : N ^ 2 * (q + 1) ≤ two_pow_cbrt_bound N q ^ 3 :=
    (le_pow_two_mono (Nat.lt_pow_succ_log_self one_lt_two _).le (by omega)).trans_eq (pow_mul 2 _ 3)
  have s : (d + 1) * two_pow_cbrt_bound N q ≤ scaled_volume_bound N q d t u := Nat.mul_le_mul_right _
    ((Nat.le_mul_of_pos_left _ (by unfold log_bound_param; omega)).trans
        (Nat.le_mul_of_pos_left _ (by norm_num)))
  calc _ ≤ 16 * two_pow_cbrt_bound N q ^ 3 * (d + 1) * (d + 1) ^ 2 := Nat.mul_le_mul (e.trans (by gcongr))
        (d.le_succ.trans (Nat.le_self_pow two_ne_zero _))
    _ = 16 * ((d + 1) * two_pow_cbrt_bound N q) ^ 3 := by ring
    _ ≤ _ := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left s 3)

theorem double_inequality_scaled_volume_sandwich (hN : 1 ≤ N) : log_bound_param N q d t u * 1024 ≤ scaled_volume_bound N q d t u * (squared_base_times_linear_param N q t + 1) ∧
    scaled_volume_bound N q d t u * (squared_base_times_linear_param N q t + 1) ≤ scaled_volume_bound N q d t u ^ 7 * (squared_base_times_linear_param N q t + 1) ^ 3 :=
  ⟨(((mul_comm _ _).trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ d.succ_pos))).trans
      scaled_volume_lower_bound_witt_vector_filtration_2).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)⟩

theorem opaque_bound (hN : 1 ≤ N) : (lifted_function_power_of_two_bounds exponential_growth_bound_power_of_two_bounds (Fintype.card (index_type_injections N q d) * d) (d + 1)
    (squared_base_times_linear_param N q t + 1)
    (number_field_height_witt.combined_degree_bound_number_field_height_witt (5 * grand_bound_to_the_eight N q d t u ^ 2)) +
        1) * number_field_height_witt.combined_degree_bound_number_field_height_witt (5 * grand_bound_to_the_eight N q d t u ^ 2) ≤
            2 ^ height_bound_witt_vector_filtration_2 N q d t u := by
  have h := size_constraints_satisfied (q := q) (d := d) (t := t) (u := u) hN
  have hz := h.cubic_growth_dominance
  have hP := scaled_volume_lower_bound_witt_vector_filtration_2 (N := N) (q := q) (d := d) (t := t) (u := u)
  have z₁ : log_bound_param N q d t u ≤ log_bound_param N q d t u * (d + 1) := Nat.le_mul_of_pos_right _ d.succ_pos
  have z₂ : d + 1 ≤ log_bound_param N q d t u * (d + 1) := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨s₁, s₂⟩ := double_inequality_scaled_volume_sandwich (q := q) (d := d) (t := t) (u := u) hN
  have hk := le_pow_two_mono (b := 2 ^ 17 * (scaled_volume_bound N q d t u * (squared_base_times_linear_param N q t + 1)))
    (witt_vector_count_upper (by omega) (mul_pow_two_le (show 5 ≤ 2 ^ 3 by norm_num) (pow_pow_two_le (h.sequence_selector_def hP).1 2))) (by omega)
  have hB := main_complexity_bound_power_of_two_bounds (s := d + 1) (by omega) (by omega) (plus_two_bounded_by_l hN) (Nat.succ_pos _)
    (le_pow_two_mono (mul_pow_two_le (show 4 ≤ 2 ^ 2 by norm_num) h.order) (by omega)) hk
  refine le_pow_two_mono (mul_pow_two_le (succ_le_pow_two_succ_power_of_two_bounds hB) hk) ?_
  rw [height_bound_witt_vector_filtration_2, mul_assoc (_ ^ 7), ← pow_succ]
  generalize scaled_volume_bound N q d t u ^ 7 * (squared_base_times_linear_param N q t + 1) ^ 3 = w at s₂ ⊢
  omega

theorem opaque_function_polynomial_bound {n R t' : ℕ} (hn : 2 ≤ n) (h₁ : 1 ≤ N) (hN : N ≤ 2 ^ n)
    (ht : t' + 1 ≤ 4 * (n + R + 1) * (n ^ 2 * (t + 1)))
    (hu : u ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1)) :
    height_bound_witt_vector_filtration_2 N (R ^ n) d t' u ≤ 2 ^ 109 * ((16 * (n + R + 1)) ^ (3 * n + 38) *
      ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7)) := by
  have log : ∀ {x a : ℕ}, x ≤ 2 ^ a → Nat.log 2 x ≤ a := fun h =>
    (Nat.log_mono_right h).trans_eq (Nat.log_pow one_lt_two _)
  have hdt := (Nat.lt_pow_succ_log_self one_lt_two ((d + 1) * (t + 1))).le
  have hd := (Nat.le_mul_of_pos_right (d + 1) t.succ_pos).trans hdt
  have ht₀ := (Nat.le_mul_of_pos_left (t + 1) d.succ_pos).trans hdt
  have hq : R ^ n + 1 ≤ (n + R + 1) ^ n := Nat.pow_lt_pow_left (by omega) (by omega)
  have hR := pow_pow_two_le (nat_le_two_pow_power_of_two_bounds R) n
  have sq : R * n + 3 * n + R + 3 ≤ (n + R + 1) ^ 2 := by
    nlinarith [Nat.zero_le (R * R), Nat.zero_le (R * n)]
  have hb : log_bound_height_and_lattice_definitions N (R ^ n) ≤ (n + R + 1) ^ 2 := by
    have := log (mul_pow_two_le (mul_pow_two_le (show 8 ≤ 2 ^ 3 by norm_num) (succ_le_pow_two_succ_power_of_two_bounds hR)) hN)
    unfold log_bound_height_and_lattice_definitions
    omega
  have hρ := nat_le_two_pow_power_of_two_bounds (n + R + 1)
  have hb' := hb.trans (pow_pow_two_le hρ 2)
  have ht' := ht.trans (mul_pow_two_le (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 4) hρ) (mul_pow_two_le (pow_pow_two_le (nat_le_two_pow_power_of_two_bounds n) 2) ht₀))
  have hl := log (x := scaled_offset N (R ^ n) t') (mul_pow_two_le
      (mul_pow_two_le (mul_pow_two_le (show 16 ≤ 2 ^ 4 by norm_num) hN) (add_le_two_pow_add (add_le_two_pow_add hb'
    (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 2) (add_le_two_pow_add (add_le_two_pow_add hN (mul_pow_two_le (succ_le_pow_two_succ_power_of_two_bounds hb') hN)) hb'))) (nat_le_two_pow_power_of_two_bounds 4))) ht')
  have hu' := log (succ_le_pow_two_succ_power_of_two_bounds (hu.trans (mul_pow_two_le (mul_pow_two_le
      (mul_pow_two_le (mul_pow_two_le (nat_le_two_pow_power_of_two_bounds 2) hR) (pow_pow_two_le (nat_le_two_pow_power_of_two_bounds n) 2)) hρ) ht₀)))
  have hY : two_pow_cbrt_bound N (R ^ n) ^ 3 ≤ 8 * (4 * (n + R + 1)) ^ n :=
    calc _ ≤ 2 ^ (3 + Nat.log 2 (N ^ 2 * (R ^ n + 1))) := le_pow_two_mono (pow_pow_two_le le_rfl 3) (by omega)
      _ ≤ 8 * ((2 ^ n) ^ 2 * (n + R + 1) ^ n) := (pow_add 2 3 _).trans_le (Nat.mul_le_mul_left _
          ((Nat.pow_log_le_self 2 (by positivity)).trans
              (Nat.mul_le_mul (Nat.pow_le_pow_left hN 2) hq)))
      _ = _ := by rw [mul_pow, show 4 ^ n = 2 ^ n * 2 ^ n from mul_pow 2 2 n, pow_two]
  have hq' := log (succ_le_pow_two_succ_power_of_two_bounds hR)
  have hd' := log hd
  have h_norm_inv : n ≤ n + R + 1 := by omega
  rw [height_bound_witt_vector_filtration_2, scaled_volume_bound, log_bound_param, order_factorization h₁, base_dim_64]
  generalize hL : Nat.log 2 ((d + 1) * (t + 1)) + 1 = L at *
  have L₁ : (n + R + 1) ^ 2 ≤ (n + R + 1) ^ 2 * L := Nat.le_mul_of_pos_right _ (by omega)
  have L₂ : 9 * L ≤ (n + R + 1) ^ 2 * L := Nat.mul_le_mul_right _ (by omega)
  generalize hz : 3 * (_ + Nat.log 2 (u + 1)) + 64 = z
  have z₁ : z ≤ 64 * ((n + R + 1) ^ 2 * L) := by omega
  have Y₁ : two_pow_cbrt_bound N (R ^ n) ^ 7 ≤ (8 * (4 * (n + R + 1)) ^ n) ^ 3 :=
    ((Nat.pow_le_pow_right (Nat.two_pow_pos _) (by norm_num)).trans_eq (pow_mul _ 3 3)).trans
        (Nat.pow_le_pow_left hY 3)
  generalize n + R + 1 = ρ at *
  calc _ ≤ 2 ^ 86 * ((1024 * (64 * (ρ ^ 2 * L) * (d + 1))) ^ 7 * (8 * (4 * ρ) ^ n) ^ 3 *
        ((64 * 2 ^ n * (4 * ρ * (ρ ^ 2 * (t + 1)))) ^ 2 * (2 * ρ ^ 2)) ^ 3) := by
        rw [mul_pow _ (two_pow_cbrt_bound _ _)]
        gcongr
        exact ht.trans (by gcongr)
    _ = 2 ^ 106 * (((2 * 2 * (4 * ρ)) ^ n) ^ 3 * (16 * ρ) ^ 38 * ((d + 1) ^ 7 * (t +
        1) ^ 6 * L ^ 7)) := by
        simp only [mul_pow _ _ n]
        ring
    _ ≤ _ := by
        rw [show 2 * 2 * (4 * ρ) = 16 * ρ by ring, ← pow_mul, ← pow_add, mul_comm n]
        exact Nat.mul_le_mul_right _ (by norm_num)

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
