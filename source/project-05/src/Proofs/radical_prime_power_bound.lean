module
public import Proofs.radical_abc_bound

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

private theorem lemma_radical_bound_prime_power (hR : radical_submultiplicative_properties) {p t m : ℕ} (hp : p.Prime)
    (hm : 0 < m) : radical_diophantine_approximation_height_bounds (p ^ t * m) ≤ p * m := by
  obtain ⟨hmul, house_pow_le_pow_house, hle, -⟩ := hR
  refine (hmul _ _).trans (Nat.mul_le_mul ?_ (hle m hm))
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [pow_zero]
    exact (hle 1 one_pos).trans hp.one_le
  · rw [house_pow_le_pow_house p t ht]
    exact hle p hp.pos

theorem positive_epsilon_implies_coprime_power_bound_main : prop_positive_epsilon_implies_conclusion_m := by
  intro hR ε K hε hK v w t p boolean_component_weight hw hvw hp h_submodule_pow_le
  obtain ⟨m, rfl⟩ := h_submodule_pow_le
  have hm : 0 < m := Nat.pos_of_mul_pos_left hw
  have habc := hK v (p ^ t * m) (v + p ^ t * m) boolean_component_weight hw hvw rfl
  have delta_bound_hypothesis : radical_diophantine_approximation_height_bounds (v * (p ^ t * m) * (v + p ^ t * m)) ≤ radical_diophantine_approximation_height_bounds (v * (v + p ^ t * m)) * (p * m) :=
    calc radical_diophantine_approximation_height_bounds (v * (p ^ t * m) * (v + p ^ t * m))
        = radical_diophantine_approximation_height_bounds (v * (v + p ^ t * m) * (p ^ t * m)) := by rw [mul_right_comm]
      _ ≤ radical_diophantine_approximation_height_bounds (v * (v + p ^ t * m)) * radical_diophantine_approximation_height_bounds (p ^ t * m) := hR.1 _ _
      _ ≤ radical_diophantine_approximation_height_bounds (v * (v + p ^ t * m)) * (p * m) :=
        Nat.mul_le_mul_left _ (lemma_radical_bound_prime_power hR hp hm)
  have existence_special_eigenvector : (p : ℝ) ^ t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  have log_height_division_bound : ((p ^ t * m : ℕ) : ℝ) / (p : ℝ) ^ t = m := by
    push_cast
    field_simp
  have hK0 : 0 ≤ K := by
    by_contra h
    have hneg : K * (radical_diophantine_approximation_height_bounds (v * (p ^ t * m) * (v + p ^ t * m)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hpos : (0 : ℝ) < ((v + p ^ t * m : ℕ) : ℝ) := by positivity
    linarith
  rw [log_height_division_bound]
  refine habc.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)) hK0)
  exact (Nat.cast_le.2 delta_bound_hypothesis).trans_eq (by push_cast; ring)

end valuation_height_bounds_4
