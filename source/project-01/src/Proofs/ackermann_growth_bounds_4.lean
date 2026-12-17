import Proofs.lattice_matrix_transfer
import Proofs.ackermann_approximation_bounds

set_option autoImplicit false
namespace complex_torus_lattice.P.ackermann_growth_bounds_3
open approximation_growth_bounds

theorem ack_5_ack_6_eq_ack_6_succ (k : ℕ) : ack 5 (ack 6 k) = ack 6 (k + 1) := (ack_succ_succ 5 k).symm

theorem ack5_one : growth_param_conditions (ack 5 1) := by
  have e0 : ack 4 0 = 13 := by rw [show ack 4 0 = ack 3 1 from ack_succ_zero 3, ack_three] <;> norm_num
  have e1 : ack 4 1 = 65533 := by
    rw [show ack 4 1 = ack 3 (ack 4 0) from ack_succ_succ 3 0, e0, ack_three] <;> norm_num
  have e2 : ack 5 1 = ack 4 (ack 4 1) := by
    rw [show ack 5 1 = ack 4 (ack 5 0) from ack_succ_succ 4 0, show ack 5 0 = ack 4 1 from ack_succ_zero 4]
  have h := add_lt_ack 4 (ack 4 1)
  unfold growth_param_conditions; rw [e2]; omega

theorem F_b_relation {n a : ℕ} (hn : growth_param_conditions n) (h : Le 99 n a) : a ≤ ack 5 (ack 5 n) := by
  have h2 : n + 99 ≤ ack 5 n := by
    have := ack_le_ack (show 2 ≤ 5 by norm_num) (le_refl n)
    rw [ack_two] at this; unfold growth_param_conditions at hn; omega
  exact (h hn).trans ((ackermann_upper_bound 99 n).trans (ack_le_ack (by norm_num) h2))

theorem fin_le_prefix {z a : ℕ} (hz : growth_param_conditions z) (h : Le 99 z a) : a ≤ ack 5 (z.factorial + 999) :=
  (h hz).trans ((ackermann_upper_bound 99 z).trans (ack_le_ack (by norm_num) (by have := Nat.self_le_factorial z; omega)))

theorem monotone_in_first_arg_ackermann_growth_bounds_7 {a b c R X Y : ℕ} (hR : growth_param_conditions R) (hac : a < c) (hbc : b < c) (hX : X ≤ power_sum_product_bound b R Y) :
    power_sum_product_bound a R X ≤ power_sum_product_bound c R Y := by
  unfold power_sum_product_bound at *
  have hA : E a R ≤ E (max a b) R := E_mono_left (le_max_left a b) R
  have hB : E b R ≤ E (max a b) R := E_mono_left (le_max_right a b) R
  have hM : growth_param_conditions (E (max a b) R) := hR.E _
  have h4 : iterated_power_tower_bounded_height_finiteness (E (max a b) R) (E (max a b) R) ≤ E c R := by
    rw [← E_succ_eq]; exact E_mono_left (Nat.succ_le_of_lt (max_lt hac hbc)) R
  generalize E (max a b) R = M at hA hB hM h4
  have morphism_evaluation_at_points : 2 ≤ Y + 2 := by omega
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM
  have h1 : X + 2 ≤ (Y + 2) ^ M + 2 := by
    have := Nat.pow_le_pow_right (show 0 < Y + 2 by omega) hB
    omega
  have t : 2 ≤ (Y + 2) ^ M := morphism_evaluation_at_points.trans ((pow_one (Y + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) hM1))
  have h2 : (Y + 2) ^ M + 2 ≤ (Y + 2) ^ (M + 1) := by
    rw [pow_succ]; nlinarith [Nat.mul_le_mul_left ((Y + 2) ^ M) morphism_evaluation_at_points]
  have h3 : (M + 1) * M ≤ iterated_power_tower_bounded_height_finiteness M M := by
    have : Le 2 M ((M + 1) * M) := Le.mul (Le.add (Le.le_of_le_R le_rfl) Le.le_of_le_default) (Le.le_of_le_R le_rfl)
    exact (this hM).trans (iterate_monotone_approximation_growth_bounds (le_trans (by norm_num) hM) M)
  calc (X + 2) ^ E a R ≤ ((Y + 2) ^ (M + 1)) ^ E a R := Nat.pow_le_pow_left (h1.trans h2) _
    _ ≤ ((Y + 2) ^ (M + 1)) ^ M := Nat.pow_le_pow_right (by positivity) hA
    _ = (Y + 2) ^ ((M + 1) * M) := (pow_mul _ _ _).symm
    _ ≤ (Y + 2) ^ E c R := Nat.pow_le_pow_right (by omega) (h3.trans h4)

theorem basic_bounds (a R X : ℕ) (hR : growth_param_conditions R) : X ≤ power_sum_product_bound a R X ∧ power_sum_product_bound a (E 1 R) X = power_sum_product_bound (a + 1) R X ∧
    ∀ n ≤ R, 4 ^ (n * n) * X ≤ power_sum_product_bound 1 R X ∧ X ^ n ≤ power_sum_product_bound 1 R X ∧
      (E 1 R * X * (E 1 R * X)) ^ 2 ≤ power_sum_product_bound 2 R X := by
  have hX : 1 ≤ X + 2 := by omega
  refine ⟨?_, by unfold power_sum_product_bound; rw [E_add_cancel], fun n hn => ⟨?_, ?_, ?_⟩⟩
  · unfold power_sum_product_bound
    have h0 : 1 ≤ E a R := le_trans (le_trans (by norm_num) hR) (E_geq_R_monotone_lower_bound a R)
    calc X ≤ X + 2 := Nat.le_add_right X 2
      _ = (X + 2) ^ 1 := (pow_one _).symm
      _ ≤ (X + 2) ^ E a R := Nat.pow_le_pow_right hX h0
  · unfold power_sum_product_bound
    have h4 : 4 ≤ (X + 2) ^ 2 := by nlinarith
    have hl : 2 * (n * n) + 1 ≤ E 1 R := le_one_of_le_enum hR (by
      repeat' first | exact Le.le_of_le_R hn | (apply Le.le_of_le_x; decide) | apply Le.add | apply Le.mul)
    calc 4 ^ (n * n) * X ≤ (X + 2) ^ (2 * (n * n)) * (X + 2) ^ 1 := by
          rw [pow_mul (X + 2) 2 (n * n), pow_one]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left h4 _) (Nat.le_add_right X 2)
      _ = (X + 2) ^ (2 * (n * n) + 1) := (pow_add _ _ _).symm
      _ ≤ (X + 2) ^ E 1 R := Nat.pow_le_pow_right hX hl
  · unfold power_sum_product_bound
    exact (Nat.pow_le_pow_left (Nat.le_add_right X 2) n).trans
      (Nat.pow_le_pow_right hX (hn.trans (E_geq_R_monotone_lower_bound 1 R)))
  · unfold power_sum_product_bound
    have hF : E 1 R * X ≤ (X + 2) ^ (E 1 R + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
        (Nat.le_add_right X 2)
    have hl : (E 1 R + 1 + (E 1 R + 1)) * 2 ≤ E 2 R := hensel_derivative_val_one_factorization (k := 1) hR (by
      repeat' first | exact Le.le_of_le_R le_rfl | (apply Le.le_of_le_x; decide) | apply Le.add | apply Le.mul)
    calc (E 1 R * X * (E 1 R * X)) ^ 2 ≤ ((X + 2) ^ (E 1 R + 1) * (X + 2) ^ (E 1 R + 1)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hF hF) 2
      _ = (X + 2) ^ ((E 1 R + 1 + (E 1 R + 1)) * 2) := by rw [← pow_add, ← pow_mul]
      _ ≤ (X + 2) ^ E 2 R := Nat.pow_le_pow_right hX hl

theorem sc_ack5_factorial_bound (H : ℕ) : Sc H (ack 5 ((ack 5 (H + 99)).factorial + 999)) := by
  have hz : growth_param_conditions (ack 5 (H + 99)) := ack5_one.mono (ack_mono_right 5 (by omega))
  have hh : ∀ h', h' ≤ H → h' ≤ ack 5 (H + 99) := fun h' h => by
    have := lt_ack_right 5 (H + 99); omega
  refine ⟨hz.mono ((Nat.self_le_factorial _).trans ((Nat.le_add_right _ 999).trans (lt_ack_right 5 _).le)),
    fun h' hh' => ⟨?_, ?_, ?_⟩⟩
  · show ack 5 ((ack 5 (h' + 99)).factorial + 999) ≤ _
    exact ack_mono_right 5 (Nat.add_le_add_right (Nat.factorial_le (ack_mono_right 5 (by omega))) 999)
  · have h1 := hh h' hh'
    refine fin_le_prefix hz ?_
    unfold matrix_quadratic_form_bounds.N.subgroup_map
    repeat' first | exact Le.le_of_le_R h1 | (apply Le.le_of_le_x; decide) | apply Le.add | apply Le.mul | apply Le.pow
  · exact fin_le_prefix hz (Le.mul Le.le_of_le_default (Le.le_of_le_R (hh h' hh')))

theorem E99_bound_by_ack6 (g : ℕ) :
    E 99 (ack 5 ((ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 999)) ≤ ack 6 (g + 9) := by
  have hG : growth_param_conditions (ack 6 g) := ack5_one.mono (by rw [← ack_succ_zero 5]; exact ack_mono_right 6 (Nat.zero_le g))
  have hg : g ≤ ack 6 g := (lt_ack_right 6 g).le
  have s1 : 32 * (g + 1) ^ 2 + 99 ≤ ack 6 (g + 1 + 1) := by
    rw [← ack_5_ack_6_eq_ack_6_succ, ← ack_5_ack_6_eq_ack_6_succ]
    refine F_b_relation hG ?_
    repeat' first | exact Le.le_of_le_R hg | (apply Le.le_of_le_x; decide) | apply Le.add | apply Le.mul | apply Le.pow
  have s2 : ack 5 (32 * (g + 1) ^ 2 + 99) ≤ ack 6 (g + 1 + 1 + 1) :=
    (ack_mono_right 5 s1).trans (ack_5_ack_6_eq_ack_6_succ _).le
  have hz : growth_param_conditions (ack 5 (32 * (g + 1) ^ 2 + 99)) := ack5_one.mono (ack_mono_right 5 (by omega))
  have main_theorem_chain_2_main_implication_chains : (ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 1197 ≤ ack 6 (g + 1 + 1 + 1 + 1 + 1) := by
    rw [← ack_5_ack_6_eq_ack_6_succ, ← ack_5_ack_6_eq_ack_6_succ]
    exact F_b_relation (hz.mono s2) (Le.add (Le.le_factorial (Le.le_of_le_R s2)) Le.le_of_le_default)
  calc E 99 _ ≤ ack 5 ((ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 999 + 2 * 99) := E_ackermann5_bound le_rfl 99
    _ ≤ ack 5 (ack 6 (g + 1 + 1 + 1 + 1 + 1)) := ack_mono_right 5 (by omega)
    _ = ack 6 (g + 1 + 1 + 1 + 1 + 1 + 1) := ack_5_ack_6_eq_ack_6_succ _
    _ ≤ ack 6 (g + 9) := ack_mono_right 6 (by omega)

theorem frame_properties (g : ℕ) : ∃ R, Sc (32 * (g + 1) ^ 2) R ∧ ∀ d, 0 < d → power_sum_product_bound 99 R d ≤ bound g d := by
  refine ⟨_, sc_ack5_factorial_bound _, fun d hd => ?_⟩
  unfold power_sum_product_bound bound
  have hA : growth_param_conditions (ack 6 (g + 9)) := ack5_one.mono (by rw [← ack_succ_zero 5]; exact ack_mono_right 6 (Nat.zero_le _))
  have modular_difference_expression_derivative : d + 2 ≤ ack 6 (g + 9) * d := by unfold growth_param_conditions at hA; nlinarith
  exact (Nat.pow_le_pow_left modular_difference_expression_derivative _).trans (Nat.pow_le_pow_right (Nat.mul_pos (ack_pos 6 _) hd) (E99_bound_by_ack6 g))

end complex_torus_lattice.P.ackermann_growth_bounds_3

theorem complex_torus_lattice.P.le_of_le_default : complex_torus_lattice.ackermann_growth_bounds_3 :=
  ⟨fun _ _ _ _ _ _ hR hac hbc hX => complex_torus_lattice.P.ackermann_growth_bounds_3.monotone_in_first_arg_ackermann_growth_bounds_7 hR hac hbc hX,
    fun a R X hR => complex_torus_lattice.P.ackermann_growth_bounds_3.basic_bounds a R X hR, complex_torus_lattice.P.ackermann_growth_bounds_3.frame_properties⟩
