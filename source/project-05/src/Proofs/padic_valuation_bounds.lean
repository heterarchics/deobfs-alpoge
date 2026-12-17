module
public import Proofs.radical_abc_bound

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

private theorem padic_val_mul_le (h : radical_submultiplicative_properties) (x y : ℤ) :
    def_abs_int_to_nat (x * y) ≤ def_abs_int_to_nat x * def_abs_int_to_nat y := by
  unfold def_abs_int_to_nat
  rw [Int.natAbs_mul]
  exact h.1 _ _

private theorem padic_val_div_le_valuation_height_bounds_5 (h : radical_submultiplicative_properties) {x y : ℤ} (hxy : x ∣ y) (hy : y ≠ 0) :
    def_abs_int_to_nat x ≤ def_abs_int_to_nat y :=
  h.2.2.2 _ _ (Int.natAbs_dvd_natAbs.mpr hxy) (Int.natAbs_ne_zero.mpr hy)

private theorem padic_val_le_natAbs (h : radical_submultiplicative_properties) {x : ℤ} (hx : x ≠ 0) : def_abs_int_to_nat x ≤ x.natAbs :=
  h.2.2.1 _ (Int.natAbs_pos.mpr hx)

private theorem padic_val_pow_le (h : radical_submultiplicative_properties) {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    def_abs_int_to_nat ((a : ℤ) ^ n) ≤ a := by
  unfold def_abs_int_to_nat
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (h.2.2.1 1 one_pos).trans ha
  · rw [h.2.1 _ _ hn]
    exact h.2.2.1 _ ha

private theorem div_divides_of_dvd {x g : ℤ} (hg : g ∣ x) : x / g ∣ x :=
  ⟨g, (Int.ediv_mul_cancel hg).symm⟩

theorem module_padic_val_bundle : prop_positive_epsilon_implies_conclusion_f := by
  intro delta_bound_hypothesis ε K hε hK a b n ha hb hsum
  set c : ℤ := -((a : ℤ) ^ n + b)
  set g : ℕ := Int.gcd ((a : ℤ) ^ n) b
  have house_pow_le_pow_house : (a : ℤ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : a ≠ 0))
  have hc : c ≠ 0 := neg_ne_zero.mpr hsum
  have key := hK ((a : ℤ) ^ n) b c (by ring) house_pow_le_pow_house hb hc
  have hga : (g : ℤ) ∣ (a : ℤ) ^ n := Int.gcd_dvd_left _ _
  have hgb : (g : ℤ) ∣ b := Int.gcd_dvd_right _ _
  have alg_elem_in_bot_over_alg_closed : (g : ℤ) ∣ c := (dvd_add hga hgb).neg_right
  have h_g_le_b : g ≤ b.natAbs := Nat.gcd_le_right _ (Int.natAbs_pos.mpr hb)
  have hR : def_abs_int_to_nat ((a : ℤ) ^ n / g * (b / g) * (c / g)) ≤
      a * b.natAbs * def_abs_int_to_nat ((a : ℤ) ^ n + b) := by
    refine (padic_val_mul_le delta_bound_hypothesis _ _).trans (Nat.mul_le_mul ((padic_val_mul_le delta_bound_hypothesis _ _).trans
      (Nat.mul_le_mul ?_ ?_)) ?_)
    · exact (padic_val_div_le_valuation_height_bounds_5 delta_bound_hypothesis (div_divides_of_dvd hga) house_pow_le_pow_house).trans (padic_val_pow_le delta_bound_hypothesis (by omega) n)
    · refine (padic_val_le_natAbs delta_bound_hypothesis ?_).trans
        (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natAbs_dvd_natAbs.mpr (div_divides_of_dvd hgb)))
      exact fun h0 ↦ hb (by rw [← Int.ediv_mul_cancel hgb, h0, zero_mul])
    · refine (padic_val_div_le_valuation_height_bounds_5 delta_bound_hypothesis (div_divides_of_dvd alg_elem_in_bot_over_alg_closed) hc).trans_eq ?_
      simp only [def_abs_int_to_nat, c, Int.natAbs_neg]
  have h_ceil_bound_3 : ((b.natAbs : ℕ) : ℝ) = |(b : ℝ)| := by simp
  have hmax : (a : ℝ) ^ n ≤ ((max |(a : ℤ) ^ n| (max |b| |c|) : ℤ) : ℝ) := by
    have h : (a : ℤ) ^ n ≤ max |(a : ℤ) ^ n| (max |b| |c|) := le_max_of_le_left (le_abs_self _)
    exact_mod_cast h
  have hg' : (g : ℝ) ≤ |(b : ℝ)| := by rw [← h_ceil_bound_3]; exact_mod_cast h_g_le_b
  have hR' : (def_abs_int_to_nat ((a : ℤ) ^ n / g * (b / g) * (c / g)) : ℝ) ≤
      (a : ℝ) * |(b : ℝ)| * def_abs_int_to_nat ((a : ℤ) ^ n + b) := by
    rw [← h_ceil_bound_3]; exact_mod_cast hR
  have abs_norm_pos_4 : 0 < K := by
    by_contra hK0
    have : K * g * (def_abs_int_to_nat ((a : ℤ) ^ n / g * (b / g) * (c / g)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hK0)
        (Nat.cast_nonneg _)) (by positivity)
    have : (0 : ℝ) < a ^ n := by positivity
    linarith
  refine hmax.trans (key.trans ?_)
  gcongr

end valuation_height_bounds_4
