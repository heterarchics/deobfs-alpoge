module
public import Proofs.bivariate_counting_estimate

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open Finset

private lemma indicator_mul_conj (P Q : Prop) :
    indicator_prop (P ∧ Q) = indicator_prop P * indicator_prop Q := by
  unfold indicator_prop
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma divisibility_set_as_map {p : ℕ} (hp : 1 ≤ p) {i M : ℕ} (h : i ≤ M) :
    {a ∈ range (p ^ M) | p ^ i ∣ a} =
      (range (p ^ (M - i))).map ⟨(p ^ i * ·), mul_right_injective₀ (pow_pos hp i).ne'⟩ := by
  have hpos : 0 < p ^ i := pow_pos hp i
  have hM : p ^ M = p ^ i * p ^ (M - i) := by rw [← pow_add, Nat.add_sub_cancel' h]
  ext a
  simp only [mem_filter, mem_range, mem_map, Function.Embedding.coeFn_mk, hM]
  constructor
  · rintro ⟨ha, c, rfl⟩
    exact ⟨c, (Nat.mul_lt_mul_left hpos).1 ha, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(Nat.mul_lt_mul_left hpos).2 hc, dvd_mul_right _ _⟩

private lemma divisibility_count_sum {p : ℕ} (hp : 1 ≤ p) {i M : ℕ} (h : i ≤ M) :
    ∑ a ∈ range (p ^ M), indicator_prop ((p : ℤ) ^ i ∣ (a : ℤ)) = (p : ℝ) ^ (M - i) := by
  classical
  simp only [indicator_prop, ← Nat.cast_pow, Int.natCast_dvd_natCast]
  rw [sum_boole, divisibility_set_as_map hp h, card_map, card_range, Nat.cast_pow]

theorem local_density_trivial_bound_proof : local_density_trivial_bound := by
  intro p hp i j M hi hj
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [avg_function_over_range, p_pow_divisibility_weierstrass_curve_modular_arithmetic, indicator_mul_conj]
  rw [← sum_mul_sum, divisibility_count_sum hp hi, divisibility_count_sum hp hj,
    Nat.cast_pow, div_eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hp0)) (pow_ne_zero _ hp0), one_mul,
    ← pow_add, ← pow_add, ← pow_mul]
  congr 1
  omega

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
