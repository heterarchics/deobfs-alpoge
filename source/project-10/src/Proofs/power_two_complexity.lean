import Proofs.diophantine_complexity_bounds_2

namespace bounded_height_framework.adelic_transcendence_setup
open E

section power_lift_condition
variable {x y a b : ℕ}
private theorem mul_pow_two_le (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem pow_pow_two_le (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem le_pow_two_mono (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem add_le_pow_two_succ (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := le_pow_two_mono h' hab
  rw [pow_succ]
  omega
private theorem succ_le_pow_two_succ_power_of_two_bounds (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := add_le_pow_two_succ h (b := 0) le_rfl (Nat.zero_le a)
end power_lift_condition

theorem exponential_complexity_bound_diophantine_complexity_bounds {b n k B κ ε : ℕ} (hB : b + 3 ≤ B) (hn : 4 ≤ n) (hnb : n ≤ b) (hk : k ≤ 2 ^ κ)
    (hε : 2 * κ + b * b + 3 * b + 60 ≤ ε) : pair_correlation_complexity.complexity_bound_pair_correlation_complexity b n k ≤ 2 ^ (19 * (n ^ 2 * B * ε * B)) := by
  have product_le_exponential : 2 * b ≤ 2 ^ b := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have : c < 2 ^ c := Nat.lt_two_pow_self
    rw [pow_succ]
    omega
  have h_two_pow_bound_2 : 2 * b ≤ 2 ^ ε := le_pow_two_mono product_le_exponential (by omega)
  have hE : 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1) ≤ 2 ^ ε :=
    le_pow_two_mono (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (show 100 ≤ 2 ^ 7 by norm_num) (show b + 1 ≤ 2 ^ b by omega)) hk)
      (succ_le_pow_two_succ_power_of_two_bounds (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) (pow_pow_two_le (show b ≤ 2 ^ b by omega) 2))
        (pow_pow_two_le product_le_exponential b)) hk))) (by omega)
  simp only [pair_correlation_complexity.complexity_bound_pair_correlation_complexity]
  generalize 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1) = E at hE
  have h_n_le_pow : n ≤ 2 ^ ε := by omega
  have hA : 4 * n * (5 + (b + 2) * E + 2 * b) ≤ 2 ^ (4 * ε) := by
    have h₁ : (b + 2) * E ≤ 2 ^ (ε + ε) := mul_pow_two_le (by omega) hE
    have h₂ : 5 + (b + 2) * E ≤ 2 ^ (ε + ε + 1) :=
      (add_comm _ _).trans_le (add_le_pow_two_succ h₁ (show 5 ≤ 2 ^ 3 by norm_num) (by omega))
    exact le_pow_two_mono (mul_pow_two_le (mul_pow_two_le (show 4 ≤ 2 ^ 2 by norm_num) h_n_le_pow) (add_le_pow_two_succ h₂ h_two_pow_bound_2 (by omega))) (by omega)
  generalize 4 * n * (5 + (b + 2) * E + 2 * b) = A at hA
  have sigma_tendsto_at_top : 16 * ε ≤ n ^ 2 * B * ε :=
    Nat.mul_le_mul_right ε ((Nat.pow_le_pow_left hn 2).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hH : (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) ≤ 2 ^ (8 * (n ^ 2 * B * ε)) := by
    refine le_pow_two_mono (pow_pow_two_le (mul_pow_two_le (pow_pow_two_le (show 3 ≤ 2 ^ 2 by norm_num) _) (pow_pow_two_le hE _)) _) ?_
    have h₁ : 2 * (25 + b) + ε * (b + 2) ≤ ε * B :=
      le_trans (by rw [show b + 3 = b + 2 + 1 from rfl, mul_add_one]; omega) (Nat.mul_le_mul_left ε hB)
    exact (Nat.mul_le_mul_right _ h₁).trans_eq (by ring)
  generalize (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) = H at hH
  generalize n ^ 2 * B * ε = W at sigma_tendsto_at_top hH
  have hY : 7 * n * H * b * E ^ 3 * A ^ 2 ≤ 2 ^ (9 * W) :=
    le_pow_two_mono (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (show 7 ≤ 2 ^ 3 by norm_num) h_n_le_pow) hH) (show b ≤ 2 ^ ε by omega))
      (pow_pow_two_le hE 3)) (pow_pow_two_le hA 2)) (by omega)
  have h₁ : 9 * W * (2 * b) ≤ 18 * (W * B) := (Nat.mul_le_mul_left _ (show 2 * b ≤ 2 * B by omega)).trans_eq (by ring)
  have h₂ : W ≤ W * B := Nat.le_mul_of_pos_right _ (by omega)
  exact le_pow_two_mono (add_le_pow_two_succ (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (mul_pow_two_le (show 100 ≤ 2 ^ 7 by norm_num)
    (show b ≤ 2 ^ ε by omega)) h_n_le_pow) (pow_pow_two_le hE 3)) hA) (pow_pow_two_le hY (2 * b))) (show 100 ≤ 2 ^ 7 by norm_num) (by omega))
    (by omega)

theorem cubic_bound_for_large_n {n : ℕ} (hn : 65 ≤ n) : 200 * lattice_approximation_construction.def_lattice_approximation_construction_4 n ≤ 2 ^ 24 * (n * n * n) := by
  have q : 65 * n ≤ n * n := Nat.mul_le_mul_right n hn
  have hb : lattice_approximation_construction.def_lattice_approximation_construction_2 n ≤ 112 * (n * n) := by
    have h₁ : (108 * n + 72) * (n + 1) = 108 * (n * n) + 180 * n + 72 := by ring
    have h₂ : threshold_max_approximation_framework 2000 n ≤ n + 2000 := by unfold threshold_max_approximation_framework; omega
    unfold lattice_approximation_construction.def_lattice_approximation_construction_2
    omega
  have hc : lattice_approximation_construction.def_lattice_approximation_construction_3 n ≤ 233 * n := by unfold lattice_approximation_construction.def_lattice_approximation_construction_3; omega
  have h₁ : lattice_approximation_construction.def_lattice_approximation_construction_2 n * lattice_approximation_construction.def_lattice_approximation_construction_3 n ≤ 26096 * (n * n * n) := (Nat.mul_le_mul hb hc).trans_eq (by ring)
  have h₂ : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
  unfold lattice_approximation_construction.def_lattice_approximation_construction_4
  omega

theorem count_bounded_by_tower {a n k u : ℕ} (hn : 65 ≤ n) (ha : 0 < a) (hu : n ≤ u) (han : a * n ≤ 1803 * u)
    (hk : k ≤ 2 ^ (48 * u)) : base_5ary_function a 2 n k + 2 ≤ 2 ^ (2 ^ 103 * (u ^ 4 * n ^ 5)) := by
  have psi_alpha : 65 * u ≤ u * u := Nat.mul_le_mul_right u (hn.trans hu)
  have ackermann_8_realization := pow_pow_two_le hk 8
  simp only [base_5ary_function, aux_func_b, bounding_function_f, scaled_argument_function, eventually_rat_approximation_pow4.base_growth_function]
  have hR : tower_exponent_fn ((4 * 2 + 2) * a) 2 n (1000 * k ^ 8) ≤ 2 ^ (1160642560 * (u * u)) := by
    have h₁ : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (385 * u) :=
      le_pow_two_mono (add_le_pow_two_succ (mul_pow_two_le (show 2 ≤ 2 ^ 1 by norm_num) (mul_pow_two_le (show 1000 ≤ 2 ^ 10 by norm_num) ackermann_8_realization))
        (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
    have h₂ : (4 * 2 + 14) * ((2 * 2 + 3) * ((4 * 2 + 2) * a) * n) + 10 * (2 + 2) ≤ 3014656 * u := by
      have : (2 * 2 + 3) * ((4 * 2 + 2) * a) * n = 70 * (a * n) := by ring
      omega
    exact le_pow_two_mono (pow_pow_two_le h₁ _) ((Nat.mul_le_mul_left _ h₂).trans_eq (by ring))
  generalize tower_exponent_fn ((4 * 2 + 2) * a) 2 n (1000 * k ^ 8) = R at hR
  obtain ⟨b, hb, b₁, b₂⟩ : ∃ b, (2 * 2 + 3) * ((4 * 2 + 2) * a) * n = b ∧ n ≤ b ∧ b + 3 ≤ 2 ^ 17 * u := by
    have : n ≤ a * n := Nat.le_mul_of_pos_left n ha
    exact ⟨70 * (a * n), by ring, by omega, by omega⟩
  rw [hb]
  have tower_function_growth_tower_construction : b * b ≤ 2 ^ 34 * (u * u) :=
    (Nat.mul_le_mul (show b ≤ 2 ^ 17 * u by omega) (show b ≤ 2 ^ 17 * u by omega)).trans_eq (by ring)
  have hF := exponential_complexity_bound_diophantine_complexity_bounds (κ := 2 ^ 33 * (u * u)) (ε := 2 ^ 36 * (u * u)) (k := 20 * R ^ 4) b₂ (by omega) b₁
    (le_pow_two_mono (mul_pow_two_le (show 20 ≤ 2 ^ 5 by norm_num) (pow_pow_two_le hR 4)) (by omega)) (by omega)
  generalize pair_correlation_complexity.complexity_bound_pair_correlation_complexity b n (20 * R ^ 4) = F at hF
  rw [show n ^ 2 * (2 ^ 17 * u) * (2 ^ 36 * (u * u)) * (2 ^ 17 * u) = 2 ^ 70 * (u * u * (u * u * n ^ 2)) by ring] at hF
  have w₁ : u * u ≤ u * u * (u * u * n ^ 2) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by positivity))
  have w₂ : u * u * (u * u * n ^ 2) * (n * n * n) = u ^ 4 * n ^ 5 := by ring
  generalize u * u * (u * u * n ^ 2) = W at hF w₁ w₂
  have hQ : 100 * (2 * R * F) ^ 3 ≤ 2 ^ (2 ^ 76 * W) :=
    le_pow_two_mono (mul_pow_two_le (show 100 ≤ 2 ^ 7 by norm_num) (pow_pow_two_le (mul_pow_two_le (mul_pow_two_le (show 2 ≤ 2 ^ 1 by norm_num) hR) hF) 3))
      (by omega)
  have w₃ : W ≤ u ^ 4 * n ^ 5 := w₂ ▸ Nat.le_mul_of_pos_right _ (by positivity)
  have hL : (100 * (2 * R * F) ^ 3) ^ (200 * lattice_approximation_construction.def_lattice_approximation_construction_4 n) ≤ 2 ^ (2 ^ 100 * (u ^ 4 * n ^ 5)) :=
    le_pow_two_mono (pow_pow_two_le hQ _) ((Nat.mul_le_mul_left _ (cubic_bound_for_large_n hn)).trans_eq (by rw [← w₂]; ring))
  generalize u ^ 4 * n ^ 5 = V at w₃ hL
  exact le_pow_two_mono (add_le_pow_two_succ (pow_pow_two_le (mul_pow_two_le (mul_pow_two_le (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) ackermann_8_realization)
    (succ_le_pow_two_succ_power_of_two_bounds (mul_pow_two_le (succ_le_pow_two_succ_power_of_two_bounds hL) hR))) 2) (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)

theorem size_bound_implies_iterated_bound_proof : size_depth_complexity_upper_bounds := by
  intro hS j hj
  have hk := hS j hj
  have h_depth_ge_64 : 64 ≤ depth j := (show 64 = 2 ^ 6 from rfl).trans_le
    (Nat.pow_le_pow_right two_pos (show 6 ≤ linear_index j by unfold linear_index; omega))
  have pair_descent : depth j ^ 9 ≤ 2 ^ (linear_index j * 9) := pow_pow_two_le le_rfl 9
  have product_bound_cubic : (depth j + 1) ^ 9 ≤ 2 ^ (1 + linear_index j * 9) := by
    have h := Nat.pow_le_pow_left (show 64 * (depth j + 1) ≤ 65 * depth j by omega) 9
    rw [mul_pow, mul_pow] at h
    refine le_trans ?_ (mul_pow_two_le (show 2 ≤ 2 ^ 1 by norm_num) pair_descent)
    omega
  have commutator_prop_imp : j ^ 4 ≤ 2 ^ (14 + j / 11 * 4) := by
    have h₁ : j / 11 < 2 ^ (j / 11) := Nat.lt_two_pow_self
    refine (Nat.pow_le_pow_left (show j ≤ 11 * 2 ^ (j / 11) by omega) 4).trans ?_
    rw [mul_pow]
    exact mul_pow_two_le (by norm_num) (pow_pow_two_le le_rfl 4)
  have main := count_bounded_by_tower (a := 3 * scaled_j j + 5) (n := depth j + 1) (u := j * (depth j + 1)) (k := size j)
    (by omega) (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    ((Nat.mul_le_mul_right _ (show 3 * scaled_j j + 5 ≤ 1803 * j by unfold scaled_j; omega)).trans_eq (mul_assoc _ _ _))
    (hk.trans_eq (by rw [mul_assoc]))
  refine le_pow_two_mono main ?_
  rw [show (j * (depth j + 1)) ^ 4 * (depth j + 1) ^ 5 = j ^ 4 * (depth j + 1) ^ 9 by ring]
  exact le_pow_two_mono (b := 36 * j + 107) (mul_pow_two_le (le_refl (2 ^ 103)) (mul_pow_two_le commutator_prop_imp product_bound_cubic)) (by unfold linear_index; omega)

end bounded_height_framework.adelic_transcendence_setup
