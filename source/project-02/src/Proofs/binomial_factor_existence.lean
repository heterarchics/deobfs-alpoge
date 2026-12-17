import Proofs.monic_splitting_finite_place

noncomputable section

open NumberField Module Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.adelic_transcendence_setup
open adelic_structure

namespace binomial_factor

theorem existence_of_root_in_kX (n c : ℕ) : ∃ s : ℕ, 0 < s ∧ s ≤ (n + 1) * (c + (n + 1)) ^ n ∧
    s * c + (n + 1) ^ (n + 1) = (c + (n + 1)) ^ (n + 1) := by
  refine ⟨∑ i ∈ Finset.range (n + 1), (c + (n + 1)) ^ i * (n + 1) ^ (n + 1 - 1 - i),
    Finset.sum_pos (fun i _ => by positivity) Finset.nonempty_range_add_one, ?_, geom_sum₂_mul_add _ _ _⟩
  refine (Finset.sum_le_card_nsmul _ _ ((c + (n + 1)) ^ n) fun i hi => ?_).trans (by simp)
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (c + (n + 1)) ^ i * (n + 1) ^ (n + 1 - 1 - i) ≤ (c + (n + 1)) ^ i * (c + (n + 1)) ^ (n + 1 - 1 - i) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
    _ = (c + (n + 1)) ^ n := by rw [← pow_add, Nat.add_sub_cancel, Nat.add_sub_cancel' hi']

end binomial_factor

theorem hypotheses_chain_c_conclusion : conjunction_of_hypotheses_chain_c := by
  intro discr height prime_count_in_range d hd
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 2 ≤ n := by omega
  obtain ⟨B, hB, h_log_height_sum⟩ := height n hn
  refine ⟨B + Real.log (2 * (n * (n + 1))), fun M => ?_⟩
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (max B (Real.exp (M + B))) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨s, hs, hsle, transcendence_basis_implies_intermediate_field_generation⟩ := binomial_factor.existence_of_root_in_kX n (2 ^ j)
  set u : ℕ := 2 ^ j + (n + 1) with hu
  have h_j_comp_u : (2 : ℝ) ^ j ≤ u := by exact_mod_cast Nat.le_add_right _ _
  have h_bounded_6 : B ≤ u := ((le_max_left _ _).trans hj.le).trans h_j_comp_u
  have hu0 : (0 : ℝ) < u := by linarith
  have nonvanishing_log_representation : M + B ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr (((le_max_right _ _).trans hj.le).trans h_j_comp_u)
  have h_log_nonneg_18 : 0 ≤ Real.log u := Real.log_natCast_nonneg u
  have hdiff : (u : ℚ) ^ (n + 1) - (n + 1) ^ (n + 1) = s * 2 ^ j := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast transcendence_basis_implies_intermediate_field_generation.symm
  obtain ⟨E, _, _, inst, α, hα, H_product_rule⟩ := (discr n ℚ u (by omega)).2.2.2 (by
    rw [← sub_ne_zero, hdiff]
    positivity)
  rw [map_natCast] at H_product_rule
  clear inst
  obtain ⟨hfin, hsum⟩ := prime_count_in_range n ℚ u (2 * (n * s)) (by omega) (by positivity) (isIntegral_natCast u) fun w hw => by
    rw [hdiff, ← mul_assoc, ← Nat.cast_mul]
    exact finite_place_power_of_two w _ j hw
  have hr : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hH : n * Real.log u - B ≤ pairwise_difference_log_height α / finrank ℚ E := by
    rw [le_div_iff₀' hr]
    exact h_log_height_sum E u α u (isIntegral_natCast u) H_product_rule h_bounded_6 fun v => by simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨E, inferInstance, inferInstance, combined_field_map n u, α, hα, by rw [valuation_map_compat, map_natCast, H_product_rule], hfin,
    by nlinarith, hsum.trans ?_⟩
  have hm : Real.log (2 * (n * s) : ℕ) ≤ Real.log (2 * (n * (n + 1))) + n * Real.log u := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : 2 * (n * s) ≤ 2 * (n * (n + 1)) * u ^ n := by
      rw [mul_assoc, mul_assoc]
      gcongr
    exact_mod_cast this
  rw [finrank_self, Nat.cast_one, one_mul]
  linarith

end bounded_height_framework.height_bound_conjectures_2.adelic_transcendence_setup
