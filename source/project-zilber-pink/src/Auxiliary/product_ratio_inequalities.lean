module
public import Auxiliary.geometric_series_ineqs

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial Finset
open scoped Polynomial ENNReal
namespace weighted_product_bounds

theorem commutative_product_upper_triangle_squared (m : ℕ) :
    (∏ j ∈ range (m + 1), (2 * j + 2)) ^ 2
      ≤ 4 * (m + 1) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, prod_range_succ _ (m + 1)]
    have key : (m + 1) * (2 * m + 4) ^ 2 ≤ (m + 2) * (2 * m + 3) ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right ((2 * m + 4) ^ 2) ih,
      Nat.mul_le_mul_left (4 * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2) key]

theorem even_product_le_pow2_odd_product {m h : ℕ} (hh : m + 1 ≤ 4 ^ h) :
    ∏ j ∈ range (m + 1), (2 * j + 2) ≤ 2 * 2 ^ h * ∏ j ∈ range (m + 1), (2 * j + 1) := by
  have h4 : (4 : ℕ) ^ h = (2 ^ h) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  refine (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) two_ne_zero).1
    ((commutative_product_upper_triangle_squared m).trans ?_)
  calc 4 * (m + 1) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2
      ≤ 4 * 4 ^ h * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := by gcongr
    _ = (2 * 2 ^ h * ∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := by rw [h4]; ring

theorem even_product_range_m_le_pow2_odd_product {m h : ℕ} (hh : m + 1 ≤ 4 ^ h) :
    ∏ j ∈ range m, (2 * j + 2) ≤ 2 * 2 ^ h * ∏ j ∈ range m, (2 * j + 1) := by
  cases m with
  | zero => have := Nat.one_le_two_pow (n := h); simp; omega
  | succ k => exact even_product_le_pow2_odd_product (by omega)

theorem shifted_even_product_identity (m : ℕ) :
    ∏ j ∈ range m, (2 * j + 4) = (m + 1) * ∏ j ∈ range m, (2 * j + 2) := by
  induction m with
  | zero => simp
  | succ m ih => rw [prod_range_succ, prod_range_succ, ih]; ring

theorem product_ratio_transfer_weighted_product_bounds_3 {ι : Type*} (s : Finset ι) (A B : ι → ℕ) (c : ℕ) (hB : ∀ j ∈ s, 0 < B j)
    (F F' : ι → ℝ≥0∞) (h : ∀ j ∈ s, (B j : ℝ≥0∞) * F' j ≤ A j * F j)
    (hc : ∏ j ∈ s, A j ≤ c * ∏ j ∈ s, B j) : ∏ j ∈ s, F' j ≤ c * ∏ j ∈ s, F j := by
  have h0 : ((∏ j ∈ s, B j : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j hj => (hB j hj).ne')
  rw [← ENNReal.mul_le_mul_iff_right h0 (ENNReal.natCast_ne_top _)]
  calc ((∏ j ∈ s, B j : ℕ) : ℝ≥0∞) * ∏ j ∈ s, F' j = ∏ j ∈ s, ((B j : ℝ≥0∞) * F' j) := by
        push_cast; rw [prod_mul_distrib]
    _ ≤ ∏ j ∈ s, ((A j : ℝ≥0∞) * F j) := prod_le_prod₀ (fun _ _ => zero_le) h
    _ = ((∏ j ∈ s, A j : ℕ) : ℝ≥0∞) * ∏ j ∈ s, F j := by push_cast; rw [prod_mul_distrib]
    _ ≤ ((c * ∏ j ∈ s, B j : ℕ) : ℝ≥0∞) * ∏ j ∈ s, F j := by gcongr
    _ = ((∏ j ∈ s, B j : ℕ) : ℝ≥0∞) * (c * ∏ j ∈ s, F j) := by push_cast; ring

theorem pow_eq_inv_two_implies_lt_one {z : ℝ≥0∞} {T : ℕ} (hz : z ^ (2 * T) = 2⁻¹) : z < 1 := by
  by_contra hc
  have h1 := one_le_pow₀ (not_lt.1 hc) (n := 2 * T)
  rw [hz] at h1
  exact absurd h1 (not_le.2 (ENNReal.inv_lt_one.2 (by norm_num)))

theorem growth_factor_growth_sequence_moments {x : ℝ≥0∞} (hx : x < 1) {c d e : ℕ} (he : 0 < e) (hc : 0 < c) (hcd : c ≤ d) :
    (c : ℝ≥0∞) * (1 - x ^ (c * e))⁻¹ ≤ d * (1 - x ^ (d * e))⁻¹ := by
  have h := beta_inv_one_minus_x_pow_beta_le_alpha hx (Nat.mul_pos hc he) (Nat.mul_le_mul_right e hcd)
  have he0 : (e : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
  rw [← ENNReal.mul_le_mul_iff_right he0 (ENNReal.natCast_ne_top _)]
  push_cast at h
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

theorem weight_mult_additive {n m : ℕ} (w : V n → ℕ) (a b : spanning_communicator_condition n m) :
    spanning_communicator_condition.wt w (a + b) = spanning_communicator_condition.wt w a + spanning_communicator_condition.wt w b := by
  simp only [spanning_communicator_condition.wt, Pi.add_apply, add_mul, sum_add_distrib]

theorem weighted_sum_bound_by_product {n m : ℕ} {x c : ℝ≥0∞} (hx : x ≤ 1) (w D : V n → ℕ) (K : ℕ) (A : spanning_communicator_condition n m → Prop)
    (hD : ∀ v, D v ≤ 2 * w v) (hA : ∀ a, A a → K ≤ a.wt D) (hc : c * x ^ K ≤ 1) :
    c * lift_sum_formula (x ^ 2) w A ≤
      ∏ v : Fin n × Fin (m + 1), (1 - x ^ (2 * w (v.1, v.2.val) - D (v.1, v.2.val)))⁻¹ := by
  have h2 : ∑' a : spanning_communicator_condition n m, x ^ a.wt (fun v => 2 * w v - D v)
      = ∏ v : Fin n × Fin (m + 1), (1 - x ^ (2 * w (v.1, v.2.val) - D (v.1, v.2.val)))⁻¹ := by
    refine Eq.trans ?_ (eq_prod_complement (m := m) x (fun v => 2 * w v - D v))
    unfold lift_sum_formula; simp
  rw [← h2, lift_sum_formula, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => ?_
  split_ifs with ha
  · have hs : a.wt D + a.wt (fun v => 2 * w v - D v) = 2 * a.wt w := by
      simp only [spanning_communicator_condition.wt, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [← mul_add, Nat.add_sub_cancel' (hD _)]; ring
    calc c * (x ^ 2) ^ a.wt w = c * x ^ a.wt D * x ^ a.wt (fun v => 2 * w v - D v) := by
          rw [← pow_mul, ← hs, pow_add, mul_assoc]
      _ ≤ c * x ^ K * x ^ a.wt (fun v => 2 * w v - D v) := by
          gcongr c * ?_ * _
          exact pow_le_pow_of_le_one zero_le hx (hA a ha)
      _ ≤ 1 * x ^ a.wt (fun v => 2 * w v - D v) := by gcongr
      _ = _ := one_mul _
  · simp

theorem power_two_u_times_z_identity {z : ℝ≥0∞} {T : ℕ} (hz : z ^ (2 * T) = 2⁻¹) (u : ℕ) :
    (2 : ℝ≥0∞) ^ u * z ^ (2 * u * T) = 1 := by
  rw [show 2 * u * T = 2 * T * u by ring, pow_mul, hz, ← mul_pow,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

theorem unconstrained_weight_product_formula {n m : ℕ} (z : ℝ≥0∞) (w : V n → ℕ) :
    lift_sum_formula (n := n) (m := m) (z ^ 2) w (fun _ => True) =
      ∏ v : Fin n × Fin (m + 1), (1 - z ^ (2 * w (v.1, v.2.val)))⁻¹ := by
  rw [eq_prod_complement]; simp only [← pow_mul]

private theorem prod_pair {n m : ℕ} (f : Fin n → ℕ → ℕ) :
    ∏ v : Fin n × Fin (m + 1), f v.1 v.2.val = ∏ i, ∏ j ∈ range (m + 1), f i j := by
  rw [Fintype.prod_prod_type]
  exact prod_congr rfl fun i _ => Fin.prod_univ_eq_prod_range (f i) (m + 1)

private theorem two_mul_sub_cancel (k q : ℕ) (hk : k ≠ 0) : 2 * (k * q) - q = (2 * k - 1) * q := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [show 2 * k'.succ - 1 = 2 * k' + 1 by omega]
  have : 2 * (k'.succ * q) = (2 * k' + 1) * q + q := by rw [Nat.succ_eq_add_one]; ring
  omega

end weighted_product_bounds

open weighted_product_bounds in
theorem evaluation_invariance_under_reduction {n m p T u h : ℕ} (hp : 0 < p) {z : ℝ≥0∞} (hz : z ^ (2 * T) = 2⁻¹)
    (hh : m + 1 ≤ 4 ^ h) (i : Fin n) :
    2 ^ u * lift_sum_formula (m := m) (z ^ 2) (weight_times_exponent p) (fun a => 2 * u * T < a.wt (weight_value_at p i)) ≤
      2 * 2 ^ h * lift_sum_formula (n := n) (m := m) (z ^ 2) (weight_times_exponent p) (fun _ => True) := by
  have coordinate_satisfies_H := pow_eq_inv_two_implies_lt_one hz
  have hD : ∀ v, weight_value_at p i v ≤ 2 * weight_times_exponent p v := by
    intro v; unfold weight_value_at weight_times_exponent; split_ifs
    · have := Nat.le_mul_of_pos_left (p ^ v.2) (show 0 < v.2 + 1 by omega); omega
    · exact Nat.zero_le _
  refine (weighted_sum_bound_by_product coordinate_satisfies_H.le (weight_times_exponent p) (weight_value_at p i) (2 * u * T) _ hD (fun a ha => ha.le)
    (power_two_u_times_z_identity hz u).le).trans ?_
  rw [unconstrained_weight_product_formula]
  have key := product_ratio_transfer_weighted_product_bounds_3 univ
    (fun v : Fin n × Fin (m + 1) => if v.1 = i then 2 * v.2.val + 2 else 1)
    (fun v => if v.1 = i then 2 * v.2.val + 1 else 1) (2 * 2 ^ h)
    (fun _ _ => by split_ifs <;> omega)
    (fun v => (1 - z ^ (2 * weight_times_exponent p (v.1, v.2.val)))⁻¹)
    (fun v => (1 - z ^ (2 * weight_times_exponent p (v.1, v.2.val) - weight_value_at p i (v.1, v.2.val)))⁻¹) ?_ ?_
  · push_cast at key ⊢; exact key
  · intro v _
    try dsimp only
    by_cases boolean_component_weight : v.1 = i
    · rw [if_pos boolean_component_weight, if_pos boolean_component_weight]
      have hw : weight_value_at p i (v.1, v.2.val) = p ^ v.2.val := by simp [weight_value_at, boolean_component_weight]
      have e1 : 2 * weight_times_exponent p (v.1, v.2.val) - weight_value_at p i (v.1, v.2.val)
          = (2 * v.2.val + 1) * p ^ v.2.val := by
        rw [hw]; simp only [weight_times_exponent]
        have : 2 * ((v.2.val + 1) * p ^ v.2.val)
            = (2 * v.2.val + 1) * p ^ v.2.val + p ^ v.2.val := by ring
        omega
      have e2 : 2 * weight_times_exponent p (v.1, v.2.val) = (2 * v.2.val + 2) * p ^ v.2.val := by
        simp only [weight_times_exponent]; ring
      rw [e1, e2]
      exact growth_factor_growth_sequence_moments coordinate_satisfies_H (pow_pos hp _) (by omega) (by omega)
    · rw [if_neg boolean_component_weight, if_neg boolean_component_weight]
      have hw : weight_value_at p i (v.1, v.2.val) = 0 := by simp [weight_value_at, boolean_component_weight]
      rw [hw, Nat.sub_zero]
  · rw [prod_pair (fun a j => if a = i then 2 * j + 2 else 1),
      prod_pair (fun a j => if a = i then 2 * j + 1 else 1)]
    try dsimp only
    rw [prod_eq_single i (fun b _ hb => by simp [hb]) (by simp),
      prod_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simpa using even_product_le_pow2_odd_product hh

open weighted_product_bounds in
theorem constrained_weighted_sum_le_unconstrained_two {n m p T u h l : ℕ} (hp : 0 < p) {z : ℝ≥0∞} (hz : z ^ (2 * T) = 2⁻¹)
    (hh : m + 1 ≤ 4 ^ h) (i0 : Fin n) :
    2 ^ u * 2 ^ (l * n) * lift_sum_formula (m := m) (z ^ 2) (weight_with_prime_power p)
        (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < a.wt (rotated_exponential p i0)) ≤
      2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n
        * lift_sum_formula (n := n) (m := m) (z ^ 2) (weight_times_exponent p) (fun _ => True) := by
  have coordinate_satisfies_H := pow_eq_inv_two_implies_lt_one hz
  obtain ⟨s, hs⟩ : ∃ s : spanning_communicator_condition n m, ∀ v, s v = if v.2.val = 0 then l * T else 0 :=
    ⟨_, fun _ => rfl⟩
  have hws : spanning_communicator_condition.wt (weight_with_prime_power p) s = n * (l * T) := by
    simp [spanning_communicator_condition.wt, hs, Fintype.sum_prod_type, Fin.sum_univ_succ, weight_with_prime_power] <;> ring
  have hwy : spanning_communicator_condition.wt (rotated_exponential p i0) s = 0 := by
    refine sum_eq_zero fun v _ => ?_
    rw [hs]; split_ifs with h0
    · simp [rotated_exponential, h0]
    · simp
  have hshift : 2 ^ (l * n) * lift_sum_formula (m := m) (z ^ 2) (weight_with_prime_power p)
        (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < a.wt (rotated_exponential p i0))
      = lift_sum_formula (m := m) (z ^ 2) (weight_with_prime_power p) (fun a => 2 * u * T < a.wt (rotated_exponential p i0)) := by
    unfold lift_sum_formula
    rw [← ENNReal.tsum_mul_left]
    refine ((add_right_injective s).tsum_eq ?_).symm.trans (tsum_congr fun b => ?_)
    · intro a ha
      rw [Function.mem_support] at ha
      have hA : (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < a.wt (rotated_exponential p i0) := by
        by_contra hn; exact ha (by rw [if_neg hn, mul_zero])
      refine ⟨a - s, funext fun v => ?_⟩
      show s v + (a v - s v) = a v
      rw [hs]
      split_ifs with h0
      · have boolean_component_weight : v = (v.1, 0) := Prod.ext rfl (Fin.ext h0)
        have := hA.1 v.1
        rw [← boolean_component_weight] at this; omega
      · omega
    · have hA : ((∀ i, l * T ≤ (s + b) (i, 0)) ∧ 2 * u * T < (s + b).wt (rotated_exponential p i0))
          ↔ 2 * u * T < b.wt (rotated_exponential p i0) := by
        rw [weight_mult_additive, hwy, zero_add]; simp [hs]
      try dsimp only
      by_cases hb : 2 * u * T < b.wt (rotated_exponential p i0)
      · rw [if_pos (hA.2 hb), if_pos hb, weight_mult_additive, hws, pow_add, ← mul_assoc,
          ← pow_mul z 2 (n * (l * T)), show 2 * (n * (l * T)) = 2 * (l * n) * T by ring,
          power_two_u_times_z_identity hz, one_mul]
      · rw [if_neg (fun h => hb (hA.1 h)), if_neg hb, mul_zero]
  have hD : ∀ v, rotated_exponential p i0 v ≤ 2 * weight_with_prime_power p v := by
    intro v; unfold rotated_exponential weight_with_prime_power; split_ifs with h1 h2
    · exact absurd h2 h1.2
    · have := Nat.le_mul_of_pos_left (p ^ v.2) (Nat.pos_of_ne_zero h1.2); omega
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  rw [mul_assoc, hshift]
  refine (weighted_sum_bound_by_product coordinate_satisfies_H.le (weight_with_prime_power p) (rotated_exponential p i0) (2 * u * T) _ hD (fun a ha => ha.le)
    (power_two_u_times_z_identity hz u).le).trans ?_
  rw [unconstrained_weight_product_formula]
  have key := product_ratio_transfer_weighted_product_bounds_3 univ
    (fun v : Fin n × Fin (m + 1) => if v.2.val = 0 then 1 else 2 * v.2.val + 2)
    (fun v => if v.2.val = 0 then 1 else if v.1 = i0 then 2 * v.2.val - 1 else 2 * v.2.val)
    (2 * 2 ^ h * (m + 1) ^ n)
    (fun _ _ => by split_ifs <;> omega)
    (fun v => (1 - z ^ (2 * weight_times_exponent p (v.1, v.2.val)))⁻¹)
    (fun v => (1 - z ^ (2 * weight_with_prime_power p (v.1, v.2.val) - rotated_exponential p i0 (v.1, v.2.val)))⁻¹) ?_ ?_
  · push_cast at key ⊢; exact key
  · intro v _
    try dsimp only
    have e2 : 2 * weight_times_exponent p (v.1, v.2.val) = (2 * v.2.val + 2) * p ^ v.2.val := by
      simp only [weight_times_exponent]; ring
    by_cases hk : v.2.val = 0
    · rw [if_pos hk, if_pos hk]
      have h1 : 2 * weight_with_prime_power p (v.1, v.2.val) - rotated_exponential p i0 (v.1, v.2.val) = 2 := by
        simp [weight_with_prime_power, rotated_exponential, hk]
      rw [h1, e2, hk]; simp
    · rw [if_neg hk, if_neg hk]
      have h1 : weight_with_prime_power p (v.1, v.2.val) = v.2.val * p ^ v.2.val := by simp [weight_with_prime_power, hk]
      by_cases boolean_component_weight : v.1 = i0
      · rw [if_pos boolean_component_weight]
        have h2 : rotated_exponential p i0 (v.1, v.2.val) = p ^ v.2.val := by simp [rotated_exponential, boolean_component_weight, hk]
        rw [h1, h2, two_mul_sub_cancel _ _ hk, e2]
        exact growth_factor_growth_sequence_moments coordinate_satisfies_H (pow_pos hp _) (by omega) (by omega)
      · rw [if_neg boolean_component_weight]
        have h2 : rotated_exponential p i0 (v.1, v.2.val) = 0 := by simp [rotated_exponential, boolean_component_weight]
        rw [h1, h2, Nat.sub_zero, e2, ← mul_assoc]
        exact growth_factor_growth_sequence_moments coordinate_satisfies_H (pow_pos hp _) (by omega) (by omega)
  · rw [prod_pair (fun _ j => if j = 0 then 1 else 2 * j + 2),
      prod_pair (fun a j => if j = 0 then 1 else if a = i0 then 2 * j - 1 else 2 * j)]
    try dsimp only
    set P := ∏ j ∈ range m, (2 * j + 2)
    set Q := ∏ j ∈ range m, (2 * j + 1)
    have hA : ∏ j ∈ range (m + 1), (if j = 0 then 1 else 2 * j + 2) = (m + 1) * P := by
      rw [prod_range_succ', if_pos (rfl : (0 : ℕ) = 0), mul_one, ← shifted_even_product_identity]
      exact prod_congr rfl fun j _ => by rw [if_neg (by omega)]; ring
    have hB : ∀ a : Fin n, ∏ j ∈ range (m + 1),
        (if j = 0 then 1 else if a = i0 then 2 * j - 1 else 2 * j)
          = if a = i0 then Q else P := by
      intro a
      rw [prod_range_succ', if_pos (rfl : (0 : ℕ) = 0), mul_one]
      by_cases ha : a = i0
      · rw [if_pos ha]
        refine prod_congr rfl fun j _ => ?_
        simp only [Nat.add_one_ne_zero, if_false, if_pos ha]
        omega
      · rw [if_neg ha]
        refine prod_congr rfl fun j _ => ?_
        simp only [Nat.add_one_ne_zero, if_false, if_neg ha]
        ring
    rw [prod_congr rfl fun a _ => hA, prod_congr rfl fun a _ => hB a]
    have hC : ∏ a : Fin n, (if a = i0 then 2 * 2 ^ h else 1) = 2 * 2 ^ h := by simp
    calc ∏ _a : Fin n, (m + 1) * P
        ≤ ∏ a : Fin n, ((m + 1) * ((if a = i0 then 2 * 2 ^ h else 1)
            * if a = i0 then Q else P)) := by
          refine prod_le_prod fun a _ => Nat.mul_le_mul_left _ ?_
          split_ifs
          · exact even_product_range_m_le_pow2_odd_product hh
          · simp
      _ = 2 * 2 ^ h * (m + 1) ^ n * ∏ a : Fin n, (if a = i0 then Q else P) := by
          rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, hC]
          ring
end valuation_weight_filtration
