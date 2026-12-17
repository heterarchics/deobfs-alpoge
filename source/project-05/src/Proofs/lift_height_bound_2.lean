module
public import Proofs.orbit_prime_divisors

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Module bounded_height_framework.V.algebraic_independence_bounding rigid_pair

private lemma lift_growth_bound_algebraic_height_bounds_2_4 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    (G g + 1) ^ 2 * (1 + 4 * G g) + 1 ≤ G' g := by
  have hG := h.1
  have h1 : 1 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_double_iterate g)
  have h2 : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_double_iterate g)
  have h4 : 4 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_double_iterate g)
  have hb : G g ≤ G^[2] g := hG.up (i := 1) le_rfl (by norm_num)
  have hsq : (G g + 1) ^ 2 ≤ G^[4] g :=
    hG.two_pow_q_le_C (hG.c_plus_8_le_C hb h1) (hG.up h2 (by norm_num))
  have h_linear_map_2 : 1 + 4 * G g ≤ G^[4] g := hG.c_plus_8_le_C (hG.up h1 (by norm_num)) (hG.entropy_subadditive h4 hb)
  exact h.le (hG.c_plus_8_le_C (hG.entropy_subadditive hsq h_linear_map_2) (hG.up h1 (by norm_num))) (by norm_num)

theorem main_theorem_12 : lift_preserves_height_bound_algebraic_height_bounds_2_4 := by
  intro G G' hGG' sum_nonneg_2 hId g F _ _ d f hd hf x
  obtain ⟨q, hq, hsum⟩ := hId g F d f hd hf
  have hlo : _ ≤ Height.logHeight (f.apply x) :=
    Height.logHeight_eval_ge (M := d - 1) (N := d) (fun a => (hq a).1) f.form (x := x)
      fun k => by simpa using congrArg (MvPolynomial.eval x) (hsum k)
  have hC := sum_nonneg_2 F (Fin 2 × Fin 2) q (G g) (G g) (Nat.cast_nonneg _) (fun a => (hq a).2.1)
    fun a m => (hq a).2.2 m
  have hG' : ((G g + 1) ^ 2 * (1 + 4 * G g) + 1 : ℝ) ≤ G' g := mod_cast lift_growth_bound_algebraic_height_bounds_2_4 hGG' g
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  have hpos : (0 : ℝ) < finrank ℚ F := mod_cast finrank_pos
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, NumberField.totalWeight_eq_finrank,
    Nat.cast_ofNat] at hlo
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlo
  simp only [normalized_log_height_resultant_iteration]
  rw [mul_div_assoc', div_add' _ _ _ hpos.ne', div_le_div_iff_of_pos_right hpos]
  simp only [Fintype.card_prod, Fintype.card_fin] at hC
  have := mul_le_mul_of_nonneg_left hG' hpos.le
  have : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F * 1 := by gcongr
  push_cast at hC
  linarith

end valuation_height_bounds_4.algebraic_height_bounds
