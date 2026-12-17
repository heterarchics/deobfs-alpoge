import Proofs.diophantine_growth_bounds
import Proofs.size_degree_exponential_bounds

namespace bounded_height_framework.eventually_rat_approximation_pow4
open E height_bound_monomial_system E.hydra_growth_complexity_bounds weighted_degree_support
open tower_data_probabilistic_independence_bounds (power_closure)

theorem monotone_in_y_growth_bounds_diophantine {y c y' a : ℕ} (h : equiv_structure 0 y c a) (le : y + c ≤ y') : equiv_structure 0 y' 0 a :=
  le_trans h (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))

theorem from_power_bound {y i a : ℕ} (h : a ≤ 2 ^ i) (le : i ≤ y) : equiv_structure 0 y 0 a :=
  tower_bound_of_single_exp (h.trans (Nat.pow_le_pow_right two_pos le))

theorem composite_step {y i a K : ℕ} (hy : 20 ≤ y) (ha : a ^ 2 ≤ 2 ^ i) (hi : i ≤ y)
    (hb : equiv_structure 0 y 0 ((2 * a ^ 2) ^ a ^ 2)) (hK : equiv_structure 0 y 0 K) : equiv_structure 0 (y + 3 * i + 100) 0 (pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a K) := by
  have n := @tower_bound_large_y 0 y hy
  have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have b : equiv_structure 0 y 0 (a ^ 2) := from_power_bound ha hi
  have A : equiv_structure 0 y 0 a := b.weight_dominate (Nat.le_self_pow two_ne_zero a)
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul hb).mul hK).add (n 1)))).mono
    (c' := 20) (by decide)
  have Ab := (((n 4).mul A).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := power_closure
    (((power_closure (n 3) (show 25 + a ^ 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega)).mul
      (power_closure E (show a ^ 2 + 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega))).mono (c' := 22) (by decide))
    (show 8 * a ^ 2 ≤ 2 ^ (i + 3) by rw [pow_add]; omega)
  have up : ∀ {c z : ℕ}, equiv_structure 0 y c z → c ≤ 30 → equiv_structure 0 (y + 2 * i + 30) 0 z := fun h hc => monotone_in_y_growth_bounds_diophantine h (by omega)
  have Y := (((((((up (n 7) (by decide)).mul (up A (by decide))).mul (monotone_in_y_growth_bounds_diophantine H (by omega))).mul
    (up b (by decide))).mul ((up E (by decide)).pow 3)).mul ((up Ab le_rfl).pow 2))).mono (c' := 20) (by decide)
  have Z := power_closure Y (show 2 * a ^ 2 ≤ 2 ^ (i + 1) by rw [pow_add]; omega)
  have X := (((((n 100).mul b).mul A).mul (E.pow 3)).mul Ab).mono (c' := 40) (by decide)
  exact monotone_in_y_growth_bounds_diophantine ((((monotone_in_y_growth_bounds_diophantine X (show _ ≤ y + 3 * i + 60 by omega)).mul (monotone_in_y_growth_bounds_diophantine Z (by omega))).add
    (monotone_in_y_growth_bounds_diophantine (n 100) (by omega))).mono (c' := 4) (by decide)) (by omega)

theorem bounded_exponential_inequality {j a : ℕ} (ha : a ≤ 2 ^ j) : 200 * lattice_approximation_construction.def_lattice_approximation_construction_4 a ≤ 2 ^ (j * 3 + 32) := by
  have one : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [pow_add, pow_mul]
  generalize 2 ^ j = P at ha one
  have h₁ : P ≤ P * P := Nat.le_mul_self P
  have h₂ : P * P ≤ P * P * P := Nat.le_mul_of_pos_right _ one
  have hl : lattice_approximation_construction.def_lattice_approximation_construction_2 a ≤ 4096 * (P * P) := by
    have : (108 * a + 72) * (a + 1) ≤ 360 * (P * P) :=
      (Nat.mul_le_mul (show _ ≤ 180 * P by omega) (show _ ≤ 2 * P by omega)).trans_eq (by ring)
    unfold lattice_approximation_construction.def_lattice_approximation_construction_2 threshold_max_approximation_framework
    omega
  have hh : lattice_approximation_construction.def_lattice_approximation_construction_2 a * lattice_approximation_construction.def_lattice_approximation_construction_3 a ≤ 4194304 * (P * P * P) :=
    (Nat.mul_le_mul hl (show _ ≤ 1024 * P by unfold lattice_approximation_construction.def_lattice_approximation_construction_3; omega)).trans_eq (by ring)
  rw [lattice_approximation_construction.def_lattice_approximation_construction_4, show P ^ 3 = P * P * P by ring]
  omega

theorem with_composed_argument {y j u a k : ℕ} (hy : 20 ≤ y) (ha : a ≤ 2 ^ j) (hu : 2 * j + 1 ≤ 2 ^ u) (hj : u + 2 * j ≤ y)
    (hk : equiv_structure 0 y 0 k) : equiv_structure 0 (y + 10 * j + 200) 0 (scaled_argument_function a k) := by
  have n := @tower_bound_large_y 0 y hy
  have main_implication_one_holds_number_theoretic_transfer : a ^ 2 ≤ 2 ^ (2 * j) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left ha 2
  have h2 : equiv_structure 0 u 0 (2 * a ^ 2) :=
    le_trans (show 2 * a ^ 2 ≤ 2 ^ (2 * j + 1) by rw [pow_add]; omega) (Nat.pow_le_pow_right two_pos hu)
  have K := ((n 20).mul (hk.pow 4)).mono (c' := 6) (by decide)
  have D := composite_step (y := y + 6) (by omega) main_implication_one_holds_number_theoretic_transfer (by omega) (monotone_in_y_growth_bounds_diophantine (power_closure h2 main_implication_one_holds_number_theoretic_transfer) (by omega))
    K.shift_y
  have m := ((monotone_in_y_growth_bounds_diophantine (((n 2).mul hk).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((monotone_in_y_growth_bounds_diophantine (n 100) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  exact monotone_in_y_growth_bounds_diophantine (power_closure Q (bounded_exponential_inequality ha)) (by omega)

theorem scaled_parameters {x a k : ℕ} (hx : 20 ≤ x) (ha : a ≤ 2 ^ x) (hk : equiv_structure 0 (2 * x + 100) 0 k) :
    equiv_structure 0 (50 * x + 500) 0 (base_5ary_function a k) := by
  have n := @tower_bound_large_y 0 (2 * x + 100) (by omega)
  have sq : ∀ {b i : ℕ}, b ≤ 2 ^ i → 6 * b ^ 2 + 1 ≤ 2 ^ (2 * i + 3) := fun {b i} h => by
    have h₁ : b ^ 2 ≤ 2 ^ (2 * i) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h 2
    have h₂ : 1 ≤ 2 ^ (2 * i) := Nat.one_le_two_pow
    rw [pow_add]
    omega
  have a₁ := sq ha
  have a₂ : 5 * (6 * a ^ 2) ^ 2 ≤ 2 ^ (2 * (2 * x + 3) + 3) := le_trans (by omega) (sq (Nat.le_of_succ_le a₁))
  have e : 20 * (6 * a ^ 2 + 1) ^ 4 ≤ 2 ^ (5 + (2 * x + 3) * 4) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
  have hu : 2 * (2 * (2 * x + 3) + 3) + 1 ≤ 2 ^ (x + 4) := by
    have : x < 2 ^ x := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have T : equiv_structure 0 (10 * x + 140) 0 (tower_exponent_fn (6 * a ^ 2) (1000 * k ^ 8)) :=
    monotone_in_y_growth_bounds_diophantine (power_closure
      ((((n 2).mul ((n 1000).mul (hk.pow 8))).add (n 2)).mono (c' := 14) (by decide)) e) (by omega)
  have M := monotone_in_y_growth_bounds_diophantine (with_composed_argument (by omega) a₂ hu (by omega) T) (show _ ≤ 50 * x + 450 by omega)
  have one := @tower_bound_large_y 0 (50 * x + 450) (by omega) 1
  have A := monotone_in_y_growth_bounds_diophantine (((n (10 ^ 4)).mul (hk.pow 8)).mono (c' := 10) (by decide)) (show _ ≤ 50 * x + 450 by omega)
  exact monotone_in_y_growth_bounds_diophantine (((A.mul (((M.add one).mul (monotone_in_y_growth_bounds_diophantine T (by omega))).add one)).pow 2).mono (c' := 20) (by decide))
    (by omega)

theorem nested_composition {d r l x : ℕ} (hx : 20 ≤ x) (hl : l ≤ x) (hr : r ≤ l) (hd : d ≤ l) (hm : witt_approximation_core.specialized_power_bound l + 1 ≤ 2 ^ x) :
    equiv_structure 0 (2 * x + 100) 0 (combined_degree_bound_bounded_height_framework (threshold_k d r witt_approximation_core.Q_times_opaque_zero_le_J l (witt_approximation_core.specialized_power_bound l) (bound_l l))) := by
  have small : ∀ {a : ℕ}, a ≤ x → equiv_structure 0 x 0 a := fun h => tower_bound_of_single_exp (h.trans Nat.lt_two_pow_self.le)
  have n := @tower_bound_large_y 0 x hx
  have M : equiv_structure 0 x 0 (witt_approximation_core.specialized_power_bound l + 1) := tower_bound_of_single_exp hm
  have double_poly_map : 2 * witt_approximation_core.specialized_power_bound l ≤ 2 ^ (x + 1) := by rw [pow_add]; omega
  have T := (n 8).mul (M.pow 2)
  have N := ((n 2).mul (T.mul ((small hl).add (n (witt_approximation_core.combined_param + 2) (by decide))))).mono (c' := 10) (by decide)
  have up : ∀ {c z : ℕ}, equiv_structure 0 x c z → c ≤ 20 → equiv_structure 0 (x + (x + 1)) 0 z := fun h hc => monotone_in_y_growth_bounds_diophantine h (by omega)
  have fac : equiv_structure 0 (x + (x + 1)) 1 (2 * witt_approximation_core.specialized_power_bound l).factorial :=
    (power_closure (tower_bound_of_single_exp double_poly_map) double_poly_map).weight_dominate (Nat.factorial_le_pow _)
  have κ : equiv_structure 0 (x + (x + 1)) 20 (bound_l l + 1) :=
    ((((up ((((n 2).mul M).add (n 2)).mul N) (by decide)).mul fac).mul (power_closure (N.add (n 1)) double_poly_map)).add
      (up (n 1) (by decide))).mono (by decide)
  have P : equiv_structure 0 (x + (x + 1)) 2 ((8 * d) ^ (d + 1)) :=
    power_closure ((n 8).mul (small (hd.trans hl)))
      ((show d + 1 ≤ x + 1 by omega).trans Nat.lt_two_pow_self.le)
  have K : equiv_structure 0 (x + (x + 1)) 40 (threshold_k d r witt_approximation_core.Q_times_opaque_zero_le_J l (witt_approximation_core.specialized_power_bound l) (bound_l l)) :=
    ((up (((n 100).mul (small (hd.trans hl))).mul ((small (hr.trans hl)).pow 4)) (by decide)).mul
      ((up (T.mul (((small hl).add (n witt_approximation_core.Q_times_opaque_zero_le_J (by decide))).add (n 1))) (by decide)).add (P.mul κ))).mono (by decide)
  exact monotone_in_y_growth_bounds_diophantine (base_bound (by omega) K.shift_y) (by omega)

theorem iterated_bound_property_holds_growth_bounds_diophantine : eventually_rat_approximation_pow4.hydra_growth_complexity_bounds := by
  intro d t
  have hs := (tower_data_probabilistic_independence_bounds.size_degree_bounds_holds d t).2.1
  have el : s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t = 8800 * (2 ^ d * (t + 2)) := by rw [s_eq_lam, witt_approximation_core.final_param_eq_54]; ring
  have scaled_lambda : rank_bound_height_bound_monomial_system d t = 88 * (2 ^ d * (t + 2)) := by rw [rank_bound_height_bound_monomial_system]; ring
  have hP : 2 ^ d ≤ 2 ^ d * (t + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hdP : d < 2 ^ d := Nat.lt_two_pow_self
  obtain ⟨x, ex⟩ : ∃ x, x = s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t + 8 := ⟨_, rfl⟩
  rw [← ex] at hs
  have Z : equiv_structure 0 (2 * x + 100) 0 (size d t) :=
    nested_composition (by omega) (by omega) (by omega) (by omega) ((le_max_right _ _).trans hs)
  have B := scaled_parameters (by omega) hs Z
  have small : ∀ {a : ℕ}, a ≤ x → equiv_structure 0 (50 * x + 500) 0 a := fun h =>
    from_power_bound (h.trans Nat.lt_two_pow_self.le) (by omega)
  have R := small (a := rank_bound_height_bound_monomial_system d t) (by omega)
  have D := small (a := d) (by omega)
  have n := @tower_bound_large_y 0 (50 * x + 500) (by omega)
  have C : equiv_structure 0 (50 * x + 500) 20 (rank_bound_height_bound_monomial_system d t * F.extended_degree_bound d (rank_bound_height_bound_monomial_system d t)) :=
    (R.mul ((n 100).mul (((n 100).mul ((D.add (n 1)).pow 3)).add ((D.add (n 1)).mul (R.pow 4))))).mono (by decide)
  have X : complexity_bound_with_B base_5ary_function d t + 1 ≤ diophantine_approximation_height_bounds.sub_fin_succ 2 (50 * x + 500 + 30) :=
    ((((C.add B).add ((B.add (n 1)).mul (monotone_in_y_growth_bounds_diophantine Z (by omega)))).add (n 1)).add (n 1)).mono (c' := 30) (by decide)
  have bounded_height_and_index_main_implication : 5 * 10 ^ 5 * 2 ^ d * (t + 2) = 500000 * (2 ^ d * (t + 2)) := by ring
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (X.trans (f_h_monotone 2 (by rw [bounded_height_and_index_main_implication]; omega)))

end bounded_height_framework.eventually_rat_approximation_pow4
