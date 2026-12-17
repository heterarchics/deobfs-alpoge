import Proofs.ball_containment_height_bounds

namespace bounded_height_framework.transcendence_height_bounds

open MvPolynomial NumberField Height Module V.algebraic_independence_bounding

theorem combined_bounds_implies_final_main : combined_bounds_implies_final := by
  intro G G' hL dominance_via_pointwise_bounds small g M r N m k B e p X q hd hX hm ne hq sec F _ _ y hy
  have hG := hL.1
  have up : ∀ i, g ≤ G^[i] g := fun i => hG.le_iterate_self i g
  have two : g + 2 ≤ G^[1] g := hG.grows_at_least_b_plus_two g
  obtain ⟨j, hj⟩ : ∃ j, j = 2 * (g + 1) := ⟨_, rfl⟩
  have j₂ : j ≤ G^[2] g := hj ▸ hG.entropy_subadditive (le_trans (by omega) two) (le_trans (by omega) two)
  have group_action_cocycle : j * g ≤ G^[3] g := hG.entropy_subadditive j₂ (up 2)
  have hw : m * j + k * j ≤ G^[3] g := le_trans (by nlinarith) group_action_cocycle
  have hd' := hd.pow j (up 3) group_action_cocycle
  obtain ⟨L, q', L₀, L₁, hq', hs, local_surjectivity_near_identity⟩ := small (G^[3] g) M r N (m * j) (k * j) B e _ X (q ^ j) hd' (hX.mono (up 3)) hw ne
    (pow_ne_zero j hq) fun i => by simpa only [map_pow, mul_pow] using (sec i).pow j
  have four : G (G^[3] g) ≤ G^[4] g := hG.iterate_bound_apply_g le_rfl
  have L₄ := L₁.trans four
  have succ : G^[3] g + 1 ≤ G^[4] g := (hG.lower_tail_sup _).trans_le four
  have key := dominance_via_pointwise_bounds (G^[5] g) M r N _ _ B e _ X q' (hd'.pow L (hG.up le_rfl (by norm_num))
    (hG.entropy_subadditive L₄ (hG.up le_rfl (by norm_num)))) (hX.mono (up 5))
    (show m * j * L + (k * j + 1) * L ≤ _ from le_trans (by nlinarith) (hG.entropy_subadditive succ L₄)) ne hq'
    (evaluation_divisibility_monotone (hG.up four (by norm_num)) hs) (fun i => by simpa only [map_pow] using local_surjectivity_near_identity i) F y hy
  set d := finrank ℚ F
  have hb : G (G^[5] g + d) ≤ G' (g + d) := hL.le (hG.iterate_bound_apply_g (hG.c_plus_8_le_C
    (hG.lift_iterate_monotone le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_iterate_self 5 _)))) (by norm_num)
  refine key.imp (eval_vanishes_monotone hb) fun h => ?_
  rw [logHeight_aeval_pow, logHeight_aeval_pow] at h
  have hL₁ : (1 : ℝ) ≤ L := Nat.one_le_cast.2 L₀
  have hj₁ : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
  have j_inv_g_eq_two : (j : ℝ) * (1 / (g + 1)) = 2 := by
    rw [hj]
    push_cast
    field_simp
  have hb' : (G (G^[5] g + d) : ℝ) ≤ L * (j * G' (g + d)) := (Nat.cast_le.2 hb).trans
    ((le_mul_of_one_le_left (by positivity) hj₁).trans (le_mul_of_one_le_left (by positivity) hL₁))
  have ht := mul_le_mul_of_nonneg_right hL₁ (logHeight_nonneg y)
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left (h.trans ?_) (one_pos.trans_le hL₁)) (one_pos.trans_le hj₁)
  have : (L : ℝ) * (j * ((k + 1 / (g + 1)) * logHeight y)) = (k * j + 2) * L * logHeight y := by
    rw [← j_inv_g_eq_two]
    ring
  push_cast
  nlinarith

end bounded_height_framework.transcendence_height_bounds
