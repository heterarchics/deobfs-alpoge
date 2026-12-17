import Proofs.witt_vector_filtration_12
import Proofs.witt_vector_inverse_bound
import Proofs.iterated_map_product_bound

namespace bounded_height_framework.witt_vector_valuation_filtration.witt_vector_degree_monotone.parameter_constraints_structure_lattice_approximation_construction

def tower_data_probabilistic_independence_bounds (z x : ℕ) : Prop := x + 2 ≤ 2 ^ 2 ^ z

theorem double_exp_product (z : ℕ) : 2 ^ 2 ^ z * 2 ^ 2 ^ z = 2 ^ 2 ^ (z + 1) := by
  rw [pow_succ 2 z, mul_two, pow_add]

theorem tower_data_probabilistic_independence_bounds.mono {z z' x : ℕ} (h : tower_data_probabilistic_independence_bounds z x) (hz : z ≤ z') : tower_data_probabilistic_independence_bounds z' x :=
  h.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hz))

theorem tower_data_probabilistic_independence_bounds.weight_dominate {z x y : ℕ} (h : tower_data_probabilistic_independence_bounds z x) (hy : y ≤ x) : tower_data_probabilistic_independence_bounds z y :=
  (Nat.add_le_add_right hy 2).trans h

theorem tower_data_probabilistic_independence_bounds.add {z a b : ℕ} (ha : tower_data_probabilistic_independence_bounds z a) (hb : tower_data_probabilistic_independence_bounds z b) : tower_data_probabilistic_independence_bounds (z + 1) (a + b) := by
  unfold tower_data_probabilistic_independence_bounds at *
  calc a + b + 2 ≤ (a + 2) * (b + 2) := by nlinarith
    _ ≤ 2 ^ 2 ^ z * 2 ^ 2 ^ z := Nat.mul_le_mul ha hb
    _ = 2 ^ 2 ^ (z + 1) := double_exp_product          z

theorem tower_data_probabilistic_independence_bounds.mul {z a b : ℕ} (ha : tower_data_probabilistic_independence_bounds z a) (hb : tower_data_probabilistic_independence_bounds z b) : tower_data_probabilistic_independence_bounds (z + 1) (a * b) := by
  unfold tower_data_probabilistic_independence_bounds at *
  calc a * b + 2 ≤ (a + 2) * (b + 2) := by nlinarith
    _ ≤ 2 ^ 2 ^ z * 2 ^ 2 ^ z := Nat.mul_le_mul ha hb
    _ = 2 ^ 2 ^ (z + 1) := double_exp_product          z

theorem tower_data_probabilistic_independence_bounds.pow {z a e w : ℕ} (ha : tower_data_probabilistic_independence_bounds z a) (he : e + 2 ≤ 2 ^ w) : tower_data_probabilistic_independence_bounds (z + w) (a ^ e) := by
  unfold tower_data_probabilistic_independence_bounds at *
  have h1 : a ^ e ≤ (a + 2) ^ e := Nat.pow_le_pow_left (by omega) e
  have h2 : 1 ≤ (a + 2) ^ e := Nat.one_le_pow _ _ (by omega)
  have h3 : 4 ≤ (a + 2) ^ 2 := by nlinarith
  calc a ^ e + 2 ≤ (a + 2) ^ e * 4 := by omega
    _ ≤ (a + 2) ^ e * (a + 2) ^ 2 := Nat.mul_le_mul_left _ h3
    _ = (a + 2) ^ (e + 2) := (pow_add _ _ _).symm
    _ ≤ (2 ^ 2 ^ z) ^ (e + 2) := Nat.pow_le_pow_left ha _
    _ ≤ (2 ^ 2 ^ z) ^ 2 ^ w := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (z + w) := by rw [← pow_mul, ← pow_add]

theorem tower_data_probabilistic_independence_bounds.sufficient_bound {z a X : ℕ} (ha : a ≤ 2 ^ X) (hX : 1 ≤ X) (hz : X + 1 ≤ 2 ^ z) :
    tower_data_probabilistic_independence_bounds z a := by
  unfold tower_data_probabilistic_independence_bounds
  have h2 : 2 ≤ 2 ^ X := by simpa using Nat.pow_le_pow_right two_pos hX
  calc a + 2 ≤ 2 ^ X + 2 ^ X := by omega
    _ = 2 ^ (X + 1) := by rw [pow_succ, mul_two]
    _ ≤ 2 ^ 2 ^ z := Nat.pow_le_pow_right two_pos hz

theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self

theorem four_n_cubed_lt_two_pow {n : ℕ} (hn : 20 ≤ n) : 4 * n ^ 3 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 20 * n ^ 2 ≤ n ^ 3 := by rw [pow_succ n 2]; nlinarith
    have h2 : 20 * n ≤ n ^ 2 := by nlinarith
    calc 4 * (n + 1) ^ 3 ≤ 2 * (4 * n ^ 3) := by nlinarith
      _ < 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

theorem pow_factorial_upper_bound {s K : ℕ} (hs : s ≤ K) :
    2 ^ s * (s + 2).factorial ≤ 2 ^ (K + (K + 1) * (K + 2)) := by
  rw [pow_add]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hs) ?_
  calc (s + 2).factorial ≤ (K + 2).factorial := Nat.factorial_le (by omega)
    _ ≤ (K + 2) ^ (K + 2) := Nat.factorial_le_pow _
    _ ≤ (2 ^ (K + 1)) ^ (K + 2) := Nat.pow_le_pow_left (succ_le_two_pow _) _
    _ = 2 ^ ((K + 1) * (K + 2)) := (pow_mul _ _ _).symm

theorem pow_factorial_lower_bound {s : ℕ} (hs : 0 < s) : 12 ≤ 2 ^ s * (s + 2).factorial := by
  have h1 : 2 ≤ 2 ^ s := by simpa using Nat.pow_le_pow_right two_pos hs
  have h2 : Nat.factorial 3 ≤ (s + 2).factorial := Nat.factorial_le (by omega)
  have h3 : Nat.factorial 3 = 6 := rfl
  nlinarith

theorem number_field_mordell_inequalities {K k L s r y_coord l : ℕ} (hk : 0 < k) (hs : 0 < s) (hr : 0 < r) (hK : s + r ≤ K)
    (hyA : y_coord = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * y_coord) :
    12 ≤ 2 ^ s * (s + 2).factorial ∧ 2 ≤ K ∧ 40 * (K + 1) ^ 2 ≤ y_coord ∧ 80 * (K + 1) ^ 4 * y_coord ≤ l ∧
      K * (10 * K + 15 + y_coord) + 1 ≤ l ∧ y_coord + 4 ≤ l ∧ K * K ≤ l ∧ 20 ≤ l := by
  have h_group_prop := pow_factorial_lower_bound hs
  have h_y_coord_bound_2 : 40 * (K + 1) ^ 2 ≤ y_coord := by omega
  have residue_ring_hom : K + 1 ≤ (K + 1) ^ 4 := by
    calc K + 1 = (K + 1) ^ 1 := (pow_one _).symm
      _ ≤ (K + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hsq : K + 1 ≤ (K + 1) ^ 2 := by nlinarith
  have bound_80k_pow4 : 80 * (K + 1) ^ 4 * y_coord ≤ l := by
    rw [hl]
    calc 80 * (K + 1) ^ 4 * y_coord = 80 * 1 * (K + 1) ^ 4 * 1 * y_coord := by ring
      _ ≤ 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * y_coord := by    gcongr; all_goals omega
  clear hl
  have y_hyp : 10 * K + 15 ≤ y_coord := by nlinarith
  have h1 : K * (10 * K + 15 + y_coord) ≤ K * (2 * y_coord) := Nat.mul_le_mul_left _ (by omega)
  have h2 : K * (2 * y_coord) + 1 ≤ 80 * (K + 1) ^ 4 * y_coord := by nlinarith
  have h3 : y_coord ≤ (K + 1) ^ 4 * y_coord := Nat.le_mul_of_pos_left _ (by positivity)
  have h4 : K * K ≤ y_coord := by nlinarith
  refine ⟨h_group_prop, by omega, h_y_coord_bound_2, bound_80k_pow4, by omega, by linarith, by linarith, by linarith⟩

theorem succ_sq_le_two_pow (l : ℕ) : (l + 1) ^ 2 ≤ 2 ^ (2 * l) :=
  calc (l + 1) ^ 2 ≤ (2 ^ l) ^ 2 := Nat.pow_le_pow_left (succ_le_two_pow l) 2
    _ = 2 ^ (2 * l) := by rw [← pow_mul, mul_comm]

theorem W_upper_bound_tower_bound_arithmetic_3 {K l W : ℕ} (k_log_pos : K ≤ l) (eval_sum_result : 10 * K + 10 ≤ l)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10)) :
    W + 2 ≤ 2 ^ (3 * l + 1) := by
  have h1 : K * (l + 10 * K + 10) + 2 ≤ 2 * (l + 1) ^ 2 := by nlinarith
  have hp : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have h2 : W + 2 ≤ 2 ^ l * (K * (l + 10 * K + 10) + 2) := by
    have e : W = 2 ^ l * (K * (l + 10 * K + 10)) := by rw [hW]; ring
    generalize K * (l + 10 * K + 10) = X at e ⊢
    generalize 2 ^ l = P at e hp ⊢
    subst e
    nlinarith only [hp]
  calc W + 2 ≤ 2 ^ l * (K * (l + 10 * K + 10) + 2) := h2
    _ ≤ 2 ^ l * (2 * 2 ^ (2 * l)) := Nat.mul_le_mul_left _
        (h1.trans (by have := succ_sq_le_two_pow l; omega))
    _ = 2 ^ (3 * l + 1) := by ring

theorem W_lower_bound_tower_bound_arithmetic_3 {K l W : ℕ} (hK : 1 ≤ K) (hW : W = K * 2 ^ l * (l + 10 * K + 10)) :
    2 ^ l * l ≤ W := by
  rw [hW]
  calc 2 ^ l * l = 1 * 2 ^ l * l := by ring
    _ ≤ K * 2 ^ l * (l + 10 * K + 10) := by gcongr; all_goals omega

theorem exponential_dominance_bound {K k L s y_coord l : ℕ} (algebra_map_mem : k ≤ 2 ^ L) (hsK : s ≤ K) (hK : 2 ≤ K)
    (hF : 12 ≤ 2 ^ s * (s + 2).factorial)
    (hyA : y_coord = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * y_coord) :
    (K + 1) * (3 * l + 2 ^ L + 10 * K + 30) ≤ 2 ^ y_coord := by
  generalize hF' : 2 ^ s * (s + 2).factorial = F at hF hl
  have h_in_weight_submodule_3 : F ≤ 2 ^ (K + (K + 1) * (K + 2)) := hF' ▸ pow_factorial_upper_bound hsK
  generalize hP : 2 ^ L = P at algebra_map_mem
  have complexification_tensor_lift : L + 1 ≤ P := hP ▸ succ_le_two_pow L
  have hsq : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h_y_coord_bound : y_coord ≤ 42 * (K + 1) ^ 2 * P := by rw [hyA]; nlinarith
  have hlb : l ≤ 3360 * ((K + 1) ^ 6 * F) * (P * P) := by
    rw [hl]
    calc 80 * k * (K + 1) ^ 4 * F * y_coord ≤
          80 * P * (K + 1) ^ 4 * F * (42 * (K + 1) ^ 2 * P) := by gcongr
      _ = 3360 * ((K + 1) ^ 6 * F) * (P * P) := by ring
  have reduction_coordinate_height_dichotomy : K + 1 ≤ (K + 1) ^ 6 := by
    calc K + 1 = (K + 1) ^ 1 := (pow_one _).symm
      _ ≤ (K + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  generalize hG : (K + 1) ^ 6 * F = G at hlb
  have wronskian_valuation_bounds_2 : 41 * (K + 1) + 1 ≤ 41 * G := by rw [← hG]; nlinarith
  have hP1 : 1 ≤ P := by omega
  have hA : P ≤ P * P := Nat.le_mul_of_pos_right _ hP1
  have hA1 : 1 ≤ P * P := by nlinarith
  have hsum : 3 * l + P + 10 * K + 30 ≤ 10121 * G * (P * P) := by nlinarith
  have house_pow_le_pow_house : 10121 * (K + 1) ^ 7 * F ≤ 2 ^ (40 * (K + 1) ^ 2) := by
    have h1 : (K + 1) ^ 7 ≤ 2 ^ (7 * K) := by
      rw [pow_mul']; exact Nat.pow_le_pow_left (succ_le_two_pow K) 7
    calc 10121 * (K + 1) ^ 7 * F ≤ 2 ^ 14 * 2 ^ (7 * K) * 2 ^ (K + (K + 1) * (K + 2)) := by
          gcongr; norm_num
      _ = 2 ^ (14 + 7 * K + (K + (K + 1) * (K + 2))) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (40 * (K + 1) ^ 2) := Nat.pow_le_pow_right two_pos (by nlinarith)
  calc (K + 1) * (3 * l + P + 10 * K + 30) ≤ (K + 1) * (10121 * G * (P * P)) :=
        Nat.mul_le_mul_left _ hsum
    _ = 10121 * (K + 1) ^ 7 * F * (P * P) := by rw [← hG]; ring
    _ ≤ 2 ^ (40 * (K + 1) ^ 2) * (P * P) := Nat.mul_le_mul_right _ house_pow_le_pow_house
    _ = 2 ^ y_coord := by rw [hyA, ← hP, ← pow_add, ← pow_add]; ring_nf

theorem lattice_invariant_bounds {K k L s r y_coord l D W T fin_suffix : ℕ} (hk : 0 < k) (algebra_map_mem : k ≤ 2 ^ L) (hs : 0 < s)
    (hr : 0 < r)
    (hK : s + r ≤ K) (hyA : y_coord = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * y_coord) (hD : D = l + 10 * K + 10)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10)) (hT : T = l + K * (10 * K + 15 + y_coord) + 1)
    (h_y_exists_4 : fin_suffix = K * (K * (10 * K + 15 + y_coord) + y_coord + 5) + 3) :
    1 ≤ K ∧ y_coord + 4 ≤ l ∧ D + 1 ≤ T ∧ T ≤ W ∧ (K + 1) ^ K ≤ W ∧ r * T + 3 ≤ r * (l - y_coord - 4) + fin_suffix ∧
      20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (fin_suffix + 12 * (K + 1))) ≤ T ∧
      2 * (s + r) ^ 2 * (D + 1) < 2 ^ l ∧ (K + 1) * (3 * l + 2 ^ L + 10 * K + 30) ≤ 2 ^ y_coord := by
  obtain ⟨h_group_prop, hK2, h_y_coord_bound_2, bound_80k_pow4, h_nf_bounds, h_y_in_ball, k_subset_k', h_log_two_nonneg_2⟩ := number_field_mordell_inequalities (L := L) hk hs hr hK hyA hl
  have k_log_pos : K ≤ l := by nlinarith only [k_subset_k', hK2]
  have hp2 : 2 ≤ 2 ^ l := by simpa using Nat.pow_le_pow_right two_pos (show 1 ≤ l by omega)
  have hWl := W_lower_bound_tower_bound_arithmetic_3 (by omega) hW
  refine ⟨by omega, h_y_in_ball, ?_, ?_, ?_, ?_, ?_, ?_,
    exponential_dominance_bound algebra_map_mem (by omega) hK2 h_group_prop hyA hl⟩
  · rw [hD, hT]; nlinarith only [hK2, Nat.zero_le (K * y_coord), Nat.zero_le (K * K)]
  · calc T ≤ 2 * l := by rw [hT]; linarith only [h_nf_bounds]
      _ ≤ 2 ^ l * l := Nat.mul_le_mul_right _ hp2
      _ ≤ W := hWl
  · calc (K + 1) ^ K ≤ (2 ^ K) ^ K := Nat.pow_le_pow_left (succ_le_two_pow K) K
      _ = 2 ^ (K * K) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ l := Nat.pow_le_pow_right two_pos k_subset_k'
      _ ≤ 2 ^ l * l := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ W := hWl
  · obtain ⟨l', hl'⟩ : ∃ l', l = l' + (y_coord + 4) := ⟨l - (y_coord + 4), by omega⟩
    have hθ : l - y_coord - 4 = l' := by omega
    have h_all_in_k1 : r ≤ K := by omega
    have := Nat.mul_le_mul_right (K * (10 * K + 15 + y_coord) + y_coord + 5) h_all_in_k1
    rw [hT, hθ, h_y_exists_4, hl']
    nlinarith only [this]
  · have h1 : fin_suffix + 12 * (K + 1) ≤ 4 * (K + 1) ^ 2 * y_coord := by rw [h_y_exists_4]; nlinarith
    calc 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (fin_suffix   + 12 * (K + 1)))
        ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial *           (4 * (K + 1) ^ 2 * y_coord)) := by gcongr
      _ = l := by rw [hl]; ring
      _ ≤ T := by omega
  · calc 2 * (s + r) ^ 2 * (D + 1) ≤ 2 * l ^ 2 * (2 * l) := by
          have eval_sum_result : 10 * K + 15 ≤ l := by
            nlinarith only [h_nf_bounds, hK2, Nat.zero_le (K * K), Nat.zero_le (K * y_coord)]
          gcongr
          · omega
          · omega
      _ = 4 * l ^ 3 := by ring
      _ < 2 ^ l := four_n_cubed_lt_two_pow h_log_two_nonneg_2

theorem tower_data_probabilistic_independence_bounds.c_plus_8_le_C {z z' a b : ℕ} (ha : tower_data_probabilistic_independence_bounds z a) (hb : tower_data_probabilistic_independence_bounds z' b) (hz : z' ≤ z) :
    tower_data_probabilistic_independence_bounds (z + 1) (a + b) :=
  ha.add (hb.mono hz)

theorem pow_two_monotone_bound {X a z : ℕ} (h : X + 1 ≤ 2 ^ a) (ha : a ≤ z) : X + 1 ≤ 2 ^ z :=
  h.trans (Nat.pow_le_pow_right two_pos ha)

theorem sum_bounded_by_pow_two_sum_exponents {a b x y : ℕ} (ha : a ≤ 2 ^ x) (hb : b ≤ 2 ^ y) (main_implication_one_holds_number_theoretic_transfer : 2 ≤ a)
    (hb2 : 2 ≤ b) :
    a + b ≤ 2 ^ (x + y) := by
  rw [pow_add]
  nlinarith

theorem y_plus_two_bounded_by_exp {K l D W Y : ℕ} (hK : 1 ≤ K) (symmetric_von_mangoldt : D + 5 ≤ 2 ^ l)
    (inv_decomp_hypotheses : W + 2 ≤ 2 ^ (3 * l + 1))
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1)) :
    Y + 2 ≤ 2 ^ (12 * K * l + 7 * K + 9) := by
  have hK1 : K + 1 ≤ 2 ^ K := succ_le_two_pow K
  have hK2 : K + 2 ≤ 2 ^ (K + 1) := by rw [pow_succ]; omega
  have fourier_parity : (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    have h1 : 2 ^ l + 1 ≤ 2 ^ (l + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := l); omega
    have h2 : (K + 1) * (D + 2) ≤ 2 ^ (K + l) := by
      rw [pow_add]; exact Nat.mul_le_mul hK1 (by omega)
    calc (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) ≤
          2 ^ (l + 1) * (2 ^ 4 * (2 ^ (K + l)) ^ 3) := by
          gcongr; norm_num
      _ = 2 ^ (4 * l + 3 * K + 5) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ (12 * K * l + 7 * K + 7) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have implies_euclidean_plane : ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) ≤
      2 ^ (12 * K * l + 7 * K + 7) := by
    have h1 : (W + 2) ^ (4 * K) + 1 ≤ 2 ^ ((3 * l + 1) * (4 * K) + 1) := by
      have : (W + 2) ^ (4 * K) ≤ 2 ^ ((3 * l + 1) * (4 * K)) :=
        calc (W + 2) ^ (4 * K) ≤ (2 ^ (3 * l + 1)) ^ (4 * K) := Nat.pow_le_pow_left inv_decomp_hypotheses _
          _ = 2 ^ ((3 * l + 1) * (4 * K)) := (pow_mul _ _ _).symm
      have h' := Nat.one_le_two_pow (n := (3 * l + 1) * (4 * K))
      rw [pow_succ]; omega
    have h2 : (K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2) ≤ 2 ^ (3 * K + 6) := by
      have h3 : (K + 2) ^ 3 ≤ 2 ^ (3 * K + 3) := by
        rw [show 3 * K + 3 = (K + 1) * 3 by ring, pow_mul]; exact Nat.pow_le_pow_left hK2 3
      have h4 : (K + 2) * (5 * (K + 1) ^ 2) ≤ 5 * (K + 2) ^ 3 := by nlinarith
      calc (K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2) ≤ 2 ^ 3 * 2 ^ (3 * K + 3) := by omega
        _ = 2 ^ (3 * K + 6) := by rw [← pow_add]; ring_nf
    calc ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2))
        ≤ 2 ^ ((3 * l + 1) * (4 * K) + 1) * 2 ^ (3 * K + 6) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (12 * K * l + 7 * K + 7) := by rw [← pow_add]; ring_nf
  have lie_adj_intertwining : K * (K + 1) ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    calc K * (K + 1) ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul (by omega) hK1
      _ = 2 ^ (2 * K) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (12 * K * l + 7 * K + 7) := Nat.pow_le_pow_right two_pos (by omega)
  have hE : 2 ≤ 2 ^ (12 * K * l + 7 * K + 7) := by
    simpa using Nat.pow_le_pow_right two_pos (show 1 ≤ 12 * K * l + 7 * K + 7 by omega)
  calc Y + 2 ≤ 4 * 2 ^ (12 * K * l + 7 * K + 7) := by omega
    _ = 2 ^ (12 * K * l + 7 * K + 9) := by
      rw [show 12 * K * l + 7 * K + 9 = (12 * K * l + 7 * K + 7) + 2 from (by ring),
        pow_add 2 (12 * K * l + 7 * K + 7) 2]
      ring

theorem linear_bound_on_l_and_L {K k L s y_coord l : ℕ} (hk : 0 < k) (hyA : y_coord = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * y_coord) :
    163 * l + L + 826 + (12 * K * l + 7 * K + 9) * 10 ^ 20 ≤ explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s := by
  unfold explicit_constant_formula_witt_vector_valuation_filtration_3
  have hF : 1 ≤ 2 ^ s * (s + 2).factorial := Nat.one_le_iff_ne_zero.mpr (by positivity)
  generalize 2 ^ s * (s + 2).factorial = F at hl hF ⊢
  have reduction_coordinate_height_dichotomy : 1 ≤ (K + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hQ : L + 1 ≤ k * (K + 1) ^ 6 * F * (L + 1) :=
    calc L + 1 = 1 * 1 * 1 * (L + 1) := by ring
      _ ≤ k * (K + 1) ^ 6 * F * (L + 1) := by gcongr; omega
  have h_y_coord_bound : y_coord ≤ 42 * (K + 1) ^ 2 * (L + 1) := by
    rw [hyA]; nlinarith only [h2, Nat.mul_le_mul_right L h2]
  have h_l_bound : l ≤ 3360 * (k * (K + 1) ^ 6 * F * (L + 1)) := by
    rw [hl]
    calc 80 * k * (K + 1) ^ 4 * F * y_coord ≤
          80 * k * (K + 1) ^ 4 * F * (42 * (K + 1) ^ 2 * (L + 1)) := by gcongr
      _ = 3360 * (k * (K + 1) ^ 6 * F * (L + 1)) := by ring
  have hR : 10 ^ 25 * k * (K + 1) ^ 7 * F * (L + 1) =
      10 ^ 25 * ((K + 1) * (k * (K + 1) ^ 6 * F * (L + 1))) := by
    ring
  rw [hR]
  generalize k * (K + 1) ^ 6 * F * (L + 1) = Q at hQ h_l_bound ⊢
  have k_log_pos : K * l ≤ 3360 * ((K + 1) * Q) :=
    calc K * l ≤ (K + 1) * (3360 * Q) := Nat.mul_le_mul (by omega) h_l_bound
      _ = 3360 * ((K + 1) * Q) := by ring
  have hQR : Q ≤ (K + 1) * Q := Nat.le_mul_of_pos_left _ (by omega)
  have k_div_r_nonneg : K + 1 ≤ (K + 1) * Q := Nat.le_mul_of_pos_right _ (by omega)
  generalize (K + 1) * Q = R at k_log_pos hQR k_div_r_nonneg ⊢
  nlinarith only [k_log_pos, hQR, k_div_r_nonneg, hQ, h_l_bound]

theorem tower_data_probabilistic_independence_bounds.entropy_subadditive {z z' a b : ℕ} (ha : tower_data_probabilistic_independence_bounds z a) (hb : tower_data_probabilistic_independence_bounds z' b) (hz : z' ≤ z) :
    tower_data_probabilistic_independence_bounds (z + 1) (a * b) :=
  ha.mul (hb.mono hz)

theorem poly_le_pow_two (l : ℕ) : 32 * (l + 1) ^ 2 ≤ 2 ^ (2 * l + 5) := by
  rw [pow_add]; have := succ_sq_le_two_pow l; norm_num; omega

theorem dense_subring_structure_construction {K k L s r y_coord l D W type_g G2 variable_inl gap_expression Y monomial_basis_function : ℕ} (hk : 0 < k) (algebra_map_mem : k ≤ 2 ^ L) (hs : 0 < s)
    (hr : 0 < r)
    (hK : s + r ≤ K) (hyA : y_coord = 2 * L + 40 * (K + 1) ^ 2)
    (hl : l = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * y_coord) (hD : D = l + 10 * K + 10)
    (hW : W = K * 2 ^ l * (l + 10 * K + 10))
    (measurable_g : type_g ≤ (2 ^ l + 2 + (D + 1) + 2) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2))
    (term_slmghy : G2 ≤ (0 + (W + 2 ^ 2 ^ L) + 2) ^ (0 + 11) ^ (2 * 9 ^ 2))
    (h_g_le_x : variable_inl = s + r + D + W + (l + K * (10 * K + 15 + y_coord) + 1) + type_g + G2 +
        (W + 2) ^ (4 * K) + 2 ^ 2 ^ L)
    (g_plus_two_le_error : gap_expression = (variable_inl + 2) ^ 20 + 10 * (K + 1) * (2 ^ 2 ^ L + 1) * W + 2 ^ l + 2 ^ l)
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1))
    (squared_polynomial_bound : monomial_basis_function = (gap_expression + 2) ^ 100 + Y) :
    (monomial_basis_function + 2) ^ (Y + 2) ^ 10 ^ 20 ≤ 2 ^ 2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s ∧ (Y + 2) ^ 10 ^ 20 ≤
                             2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s := by
  obtain ⟨-, hK2, -, -, h_nf_bounds, -, k_subset_k', h_log_two_nonneg_2⟩ := number_field_mordell_inequalities (L := L) hk hs hr hK hyA hl
  have k_log_pos : K ≤ l := by nlinarith only [k_subset_k', hK2]
  have eval_sum_result : 10 * K + 15 ≤ l := by nlinarith
                                                 only [h_nf_bounds, hK2, Nat.zero_le (K * K), Nat.zero_le (K * y_coord)]
  have inv_decomp_hypotheses := W_upper_bound_tower_bound_arithmetic_3 k_log_pos (by omega) hW
  have hWl := W_lower_bound_tower_bound_arithmetic_3 (by omega) hW
  have h_pow_ne_zero_2 : 2 * l ≤ 2 ^ l := by
    have := four_n_cubed_lt_two_pow h_log_two_nonneg_2
    have : l ≤ l ^ 3 := by
      calc l = l ^ 1 := (pow_one l).symm
        _ ≤ l ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hp2 : 2 ≤ 2 ^ l := by omega
  have symmetric_von_mangoldt : D + 5 ≤ 2 ^ l := by omega
  have h_2l_le_w : 2 * l ≤ W := by
    have : 2 * l ≤ 2 ^ l * l := Nat.mul_le_mul_right l hp2
    omega
  obtain ⟨z, hz⟩ : ∃ z, z = 163 * l + L + 800 := ⟨_, rfl⟩
  have coordinate_satisfies_H : ∀ a, a ≤ z → a + 1 ≤ 2 ^ z :=
      fun a ha => (Nat.succ_le_succ ha).trans (succ_le_two_pow z)
  have scaled_product_as_nonneg_real : tower_data_probabilistic_independence_bounds z W := tower_data_probabilistic_independence_bounds.sufficient_bound (X := 3 * l + 1) (by omega) (by omega) (coordinate_satisfies_H _ (by omega))
  have sequence_property_transfer_transcendence_vanishing_closure : ∀ a, a ≤ W → tower_data_probabilistic_independence_bounds z a := fun a ha => scaled_product_as_nonneg_real.weight_dominate ha
  have t2 : tower_data_probabilistic_independence_bounds z 2 := tower_data_probabilistic_independence_bounds.sufficient_bound (X := 1) (by norm_num) le_rfl (coordinate_satisfies_H 1 (by omega))
  have probabilistic_independence : tower_data_probabilistic_independence_bounds z type_g := by
    have hb : 2 ^ l + 2 + (D + 1) + 2 ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
    have he : (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) ≤ 2 ^ (162 * (l + 1)) := by
      have : 2 ^ l + 2 + 11 ≤ 2 ^ (l + 1) := by rw [pow_succ]; omega
      calc (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) ≤ (2 ^ (l + 1)) ^ (2 * 9 ^ 2) :=
            Nat.pow_le_pow_left this _
        _ = 2 ^ (162 * (l + 1)) := by rw [← pow_mul]; ring_nf
    have h_affine_map_bound : type_g ≤ 2 ^ ((l + 1) * 2 ^ (162 * (l + 1))) :=
      calc type_g ≤ (2 ^ (l + 1)) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) :=
            measurable_g.trans (Nat.pow_le_pow_left hb _)
        _ ≤ (2 ^ (l + 1)) ^ 2 ^ (162 * (l + 1)) := Nat.pow_le_pow_right (by positivity) he
        _ = 2 ^ ((l + 1) * 2 ^ (162 * (l + 1))) := (pow_mul _ _ _).symm
    have h_r_bound_le_qy : 1 ≤ 2 ^ (162 * (l + 1)) := Nat.one_le_two_pow
    have linear_le_tower : l + 2 ≤ 2 ^ (l + 1) := succ_le_two_pow (l + 1)
    refine tower_data_probabilistic_independence_bounds.sufficient_bound h_affine_map_bound (Nat.mul_pos (by omega) h_r_bound_le_qy)
        (pow_two_monotone_bound (a := 163 * (l + 1)) ?_ (by omega))
    have e : 2 ^ (163 * (l + 1)) = 2 ^ (l + 1) * 2 ^ (162 * (l + 1)) := by rw [← pow_add]; ring_nf
    rw [e]
    generalize 2 ^ (162 * (l + 1)) = V at h_r_bound_le_qy ⊢
    calc (l + 1) * V + 1 ≤ (l + 2) * V := by nlinarith only [h_r_bound_le_qy]
      _ ≤ 2 ^ (l + 1) * V := Nat.mul_le_mul_right _ linear_le_tower
  have probabilistic_independence_bounds_2 : tower_data_probabilistic_independence_bounds z G2 := by
    have h_pow_le_n : 2 ≤ 2 ^ 2 ^ L := by simpa using Nat.pow_le_pow_right two_pos
                                            (Nat.one_le_two_pow (n := L))
    have hb : 0 + (W + 2 ^ 2 ^ L) + 2 ≤ 2 ^ (3 * l + 1 + 2 ^ L) := by
      have := sum_bounded_by_pow_two_sum_exponents (a := W + 2) (b := 2 ^ 2 ^ L) inv_decomp_hypotheses le_rfl (by omega) h_pow_le_n
      omega
    obtain ⟨c, hc⟩ : ∃ c, c = 648 := ⟨_, rfl⟩
    have he : (0 + 11) ^ (2 * 9 ^ 2) ≤ 2 ^ c :=
      calc (0 + 11) ^ (2 * 9 ^ 2) ≤ 16 ^ (2 * 9 ^ 2) := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ c := by
          rw [hc, show (16 : ℕ) = 2 ^ 4 from rfl, ← pow_mul]; exact congrArg (fun e => 2 ^ e)
              (by norm_num)
    have g2_bound : G2 ≤ 2 ^ ((3 * l + 1 + 2 ^ L) * 2 ^ c) :=
      calc G2 ≤ (2 ^ (3 * l + 1 + 2 ^ L)) ^ (0 + 11) ^ (2 * 9 ^ 2) :=
            term_slmghy.trans (Nat.pow_le_pow_left hb _)
        _ ≤ (2 ^ (3 * l + 1 + 2 ^ L)) ^ 2 ^ c := Nat.pow_le_pow_right (by positivity) he
        _ = 2 ^ ((3 * l + 1 + 2 ^ L) * 2 ^ c) := (pow_mul _ _ _).symm
    refine tower_data_probabilistic_independence_bounds.sufficient_bound g2_bound (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
      (pow_two_monotone_bound (a := 3 * l + L + 3 + c) ?_ (by omega))
    have h1 : 3 * l + 2 ≤ 2 ^ (3 * l + L + 2) :=
      (succ_le_two_pow (3 * l + 1)).trans (Nat.pow_le_pow_right two_pos (by omega))
    have h2 : 2 ^ L ≤ 2 ^ (3 * l + L + 2) := Nat.pow_le_pow_right two_pos (by omega)
    have h3 : 3 * l + 2 + 2 ^ L ≤ 2 ^ (3 * l + L + 3) := by rw [pow_succ]; omega
    have h4 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    rw [pow_add]
    generalize (2 : ℕ) ^ c = V at h4 ⊢
    calc (3 * l + 1 + 2 ^ L) * V + 1 ≤ (3 * l + 2 + 2 ^ L) * V := by nlinarith only [h4]
      _ ≤ 2 ^ (3 * l + L + 3) * V := Nat.mul_le_mul_right _ h3
  have h_probabilistic_independence : tower_data_probabilistic_independence_bounds z ((W + 2) ^ (4 * K)) := by
    have hb : (W + 2) ^ (4 * K) ≤ 2 ^ ((3 * l + 1) * (4 * K)) :=
      calc (W + 2) ^ (4 * K) ≤ (2 ^ (3 * l + 1)) ^ (4 * K) := Nat.pow_le_pow_left inv_decomp_hypotheses _
        _ = 2 ^ ((3 * l + 1) * (4 * K)) := (pow_mul _ _ _).symm
    refine tower_data_probabilistic_independence_bounds.sufficient_bound hb (Nat.mul_pos (by omega) (by omega))
        (pow_two_monotone_bound (a := 2 * l + 5) ?_ (by omega))
    have h1 : (3 * l + 1) * (4 * K) ≤ (3 * l + 1) * (4 * l) := Nat.mul_le_mul_left _ (by omega)
    have h2 := poly_le_pow_two l
    nlinarith only [h1, h2]
  have h_independence_bounds : tower_data_probabilistic_independence_bounds z (2 ^ 2 ^ L) :=
    tower_data_probabilistic_independence_bounds.sufficient_bound le_rfl Nat.one_le_two_pow (pow_two_monotone_bound (a := L + 1)
      (by rw [pow_succ]; have := Nat.one_le_two_pow (n := L); omega) (by omega))
  have tX : tower_data_probabilistic_independence_bounds (z + 8) variable_inl := by
    rw [h_g_le_x]
    have := (((((((sequence_property_transfer_transcendence_vanishing_closure s (by omega)).c_plus_8_le_C (sequence_property_transfer_transcendence_vanishing_closure r (by omega)) le_rfl).c_plus_8_le_C (sequence_property_transfer_transcendence_vanishing_closure D (by omega))
        (by omega)).c_plus_8_le_C
      scaled_product_as_nonneg_real (by omega)).c_plus_8_le_C (sequence_property_transfer_transcendence_vanishing_closure (l + K * (10 * K + 15 + y_coord) + 1) (by omega)) (by omega)).c_plus_8_le_C probabilistic_independence
                                     (by omega)).c_plus_8_le_C probabilistic_independence_bounds_2 (by omega)).c_plus_8_le_C h_probabilistic_independence
      (by omega)
    exact (this.c_plus_8_le_C h_independence_bounds (by omega)).mono (by omega)
  have h_independence_bounds_2 : tower_data_probabilistic_independence_bounds (z + 9) (variable_inl + 2) := tX.c_plus_8_le_C t2 (by omega)
  have h_prob_bounds : tower_data_probabilistic_independence_bounds (z + 9 + 5) ((variable_inl + 2) ^ 20) := h_independence_bounds_2.pow (by norm_num)
  have t10 : tower_data_probabilistic_independence_bounds z 10 := tower_data_probabilistic_independence_bounds.sufficient_bound (X := 4) (by norm_num) (by norm_num) (coordinate_satisfies_H 4 (by omega))
  have h_prob_independence_3 : tower_data_probabilistic_independence_bounds z (2 ^ 2 ^ L + 1) := by
    refine tower_data_probabilistic_independence_bounds.sufficient_bound (X := 2 ^ L + 1) ?_ (by omega)
        (pow_two_monotone_bound (a := L + 2) ?_ (by omega))
    · rw [pow_succ]; have := Nat.one_le_two_pow (n := 2 ^ L); omega
    · rw [pow_add]; have := Nat.one_le_two_pow (n := L); omega
  have drop_prefix_x : tower_data_probabilistic_independence_bounds z (2 ^ l) := tower_data_probabilistic_independence_bounds.sufficient_bound le_rfl (by omega) (coordinate_satisfies_H l (by omega))
  have auxiliary_expr_a23 : tower_data_probabilistic_independence_bounds (z + 3) (10 * (K + 1) * (2 ^ 2 ^ L + 1) * W) :=
    ((t10.mul (sequence_property_transfer_transcendence_vanishing_closure _ (by omega))).entropy_subadditive h_prob_independence_3 (by omega)).entropy_subadditive scaled_product_as_nonneg_real (by omega)
  have theta_diff_in_valuation_subring : tower_data_probabilistic_independence_bounds (z + 17) gap_expression := by
    rw [g_plus_two_le_error]
    exact (((h_prob_bounds.c_plus_8_le_C auxiliary_expr_a23 (by omega)).c_plus_8_le_C drop_prefix_x (by omega)).c_plus_8_le_C drop_prefix_x (by omega)).mono (by omega)
  have h_indep_bound : tower_data_probabilistic_independence_bounds (z + 18 + 7) ((gap_expression + 2) ^ 100) := (theta_diff_in_valuation_subring.c_plus_8_le_C t2 (by omega)).pow (by norm_num)
  have h_kappa_prop : Y + 2 ≤ 2 ^ (12 * K * l + 7 * K + 9) := y_plus_two_bounded_by_exp (by omega) symmetric_von_mangoldt inv_decomp_hypotheses hY
  have norm_via_algebra_map : tower_data_probabilistic_independence_bounds z Y := by
    refine tower_data_probabilistic_independence_bounds.sufficient_bound (X := 12 * K * l + 7 * K + 9) (by omega) (by omega)
      (pow_two_monotone_bound (a := 2 * l + 5) ?_ (by omega))
    have h1 : 12 * K * l ≤ 12 * l * l := by nlinarith only [k_log_pos]
    have h2 := poly_le_pow_two l
    nlinarith only [h1, h2, k_log_pos]
  have q_parameter : tower_data_probabilistic_independence_bounds (z + 26) monomial_basis_function := by
    rw [squared_polynomial_bound]; exact (h_indep_bound.c_plus_8_le_C norm_via_algebra_map (by omega)).mono (by omega)
  have hA : (Y + 2) ^ 10 ^ 20 ≤ 2 ^ ((12 * K * l + 7 * K + 9) * 10 ^ 20) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h_kappa_prop _
  have hM := linear_bound_on_l_and_L hk hyA hl
  have house_bound_z : z + 26 + (12 * K * l + 7 * K + 9) * 10 ^ 20 ≤ explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s := by rw [hz]; linarith
  refine ⟨?_, hA.trans (Nat.pow_le_pow_right two_pos (by linarith))⟩
  calc (monomial_basis_function + 2) ^ (Y + 2) ^ 10 ^ 20 ≤ (2 ^ 2 ^ (z + 26)) ^ (Y + 2) ^ 10 ^ 20 :=
        Nat.pow_le_pow_left q_parameter _
    _ ≤ (2 ^ 2 ^ (z + 26)) ^ 2 ^ ((12 * K * l + 7 * K + 9) * 10 ^ 20) :=
      Nat.pow_le_pow_right (by positivity) hA
    _ = 2 ^ 2 ^ (z + 26 + (12 * K * l + 7 * K + 9) * 10 ^ 20) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ 2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos house_bound_z)

end bounded_height_framework.witt_vector_valuation_filtration.witt_vector_degree_monotone.parameter_constraints_structure_lattice_approximation_construction
