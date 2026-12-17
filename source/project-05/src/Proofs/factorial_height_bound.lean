module
public import Proofs.radical_abc_bound

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Filter

private lemma factorial_height_lower_bound (term_zudnvw : perfect_power_bound) {K : ℝ}
    (hK : factorial_plus_b_bound (1 / 4) K) {b : ℤ} (hb : b ≠ 0) {n : ℕ}
    (hn : def_squarefree ((n.factorial : ℤ) + b).natAbs) (number_field_height_bound_main : b.natAbs ≤ n.factorial) :
    (n.factorial : ℝ) ^ 3 ≤ 32 * (K * |(b : ℝ)|) ^ 8 * |(b : ℝ)| ^ 10 * (4 ^ 10 : ℝ) ^ n := by
  set m := ((n.factorial : ℤ) + b).natAbs with hm
  have kernel_nonzero : (n.factorial : ℤ) + b ≠ 0 := fun h =>
    hn.1.ne' (by rw [hm, h]; rfl)
  have delta_bound_hypothesis : radical_diophantine_approximation_height_bounds m ^ 2 ≤ m := term_zudnvw 2 m hn
  have remainder_bound : m ≤ n.factorial + b.natAbs := by simpa using Int.natAbs_add_le (n.factorial : ℤ) b
  have hB : (b.natAbs : ℝ) = |(b : ℝ)| := by push_cast [Nat.cast_natAbs]; rfl
  have effective_transfer_property_holds : |(b : ℝ)| ≤ n.factorial := by rw [← hB]; exact_mod_cast number_field_height_bound_main
  have hr : (radical_diophantine_approximation_height_bounds m : ℝ) ^ 2 ≤ 2 * n.factorial := by
    have : (m : ℝ) ≤ n.factorial + |(b : ℝ)| := by rw [← hB]; exact_mod_cast remainder_bound
    have h2 : ((radical_diophantine_approximation_height_bounds m : ℕ) : ℝ) ^ 2 ≤ m := by exact_mod_cast delta_bound_hypothesis
    linarith
  set F : ℝ := (n.factorial : ℝ)
  set B : ℝ := |(b : ℝ)|
  set r : ℝ := (radical_diophantine_approximation_height_bounds m : ℝ)
  have hF : 0 < F := by positivity
  have hX : 0 ≤ 4 ^ n * B * r := by positivity
  have z_sub_x_ne_zero : F ^ 8 ≤ (K * B) ^ 8 * (4 ^ n * B * r) ^ 10 := by
    calc F ^ 8 ≤ (K * B * (4 ^ n * B * r) ^ (1 + 1 / 4 : ℝ)) ^ 8 :=
          pow_le_pow_left₀ hF.le (hK b n hb kernel_nonzero) 8
      _ = (K * B) ^ 8 * (4 ^ n * B * r) ^ 10 := by
          rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 + 1 / 4 : ℝ)) 8, ← Real.rpow_mul hX]
          norm_num
  have h5 : (r ^ 2) ^ 5 ≤ (2 * F) ^ 5 := pow_le_pow_left₀ (by positivity) hr 5
  have key : F ^ 5 * F ^ 3 ≤ F ^ 5 * (32 * (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n) := by
    calc F ^ 5 * F ^ 3 = F ^ 8 := by ring
      _ ≤ (K * B) ^ 8 * (4 ^ n * B * r) ^ 10 := z_sub_x_ne_zero
      _ = (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n * (r ^ 2) ^ 5 := by
          rw [← pow_mul, mul_comm 10 n, pow_mul]; ring
      _ ≤ (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n * (2 * F) ^ 5 := by gcongr
      _ = F ^ 5 * (32 * (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n) := by ring
  exact le_of_mul_le_mul_left key (by positivity)

theorem restatement_of_factorial_result : quarter_bound_implies_factorial_result := by
  rintro term_zudnvw ⟨K, hK⟩ b hb
  set C : ℝ := 32 * (K * |(b : ℝ)|) ^ 8 * |(b : ℝ)| ^ 10
  have hC : 0 < C + 1 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 <|
    (FloorSemiring.tendsto_pow_div_factorial_atTop (4 ^ 10 : ℝ)).eventually_lt_const
      (one_div_pos.2 hC)
  refine (Set.finite_lt_nat (max N b.natAbs)).subset fun n hn => ?_
  by_contra hlt
  have h_n_inl : N ≤ n := le_of_max_le_left (not_lt.1 hlt)
  have number_field_height_bound_main : b.natAbs ≤ n.factorial := (le_of_max_le_right (not_lt.1 hlt)).trans n.self_le_factorial
  have h_poly_ineq := factorial_height_lower_bound term_zudnvw hK hb hn number_field_height_bound_main
  have hlt' := hN n h_n_inl
  have hF : (0 : ℝ) < n.factorial := by positivity
  have spectrum_map_composition_2 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_lt_div_iff₀ hF hC, one_mul] at hlt'
  have : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 3 := le_self_pow₀ spectrum_map_composition_2 (by norm_num)
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 ^ 10) n]

end valuation_height_bounds_4

end
