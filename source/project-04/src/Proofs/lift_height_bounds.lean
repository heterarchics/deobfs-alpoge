import Proofs.transcendence_height_bounds
import Proofs.ball_containment_height_bounds

namespace bounded_height_framework.transcendence_height_bounds

open MvPolynomial NumberField Height Module V.algebraic_independence_bounding

variable {M r N : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ}

theorem transcendence_data_transcendence_height_bounds_2.bounded_degree_polynomial_family.Le_add_right {X : transcendence_data_transcendence_height_bounds_2 M} {m k : ℕ} {f : X.K} (h : X.bounded_degree_polynomial_family B m k f) (l : ℕ) :
    X.bounded_degree_polynomial_family B m (k + l) f := fun O b a c d => (h O b a c d).imp fun u hu => ⟨hu.1, by
  convert mul_mem (pow_mem (d 0) l) hu.2.1 using 1
  rw [X.one, pow_add, one_div, inv_pow]
  field_simp, hu.2.2⟩

theorem transcendence_data_transcendence_height_bounds_2.reduction_axioms.implies_transcendence_height_bounds_2 {X : transcendence_data_transcendence_height_bounds_2 M} {a b : ℕ} {v : Fin N → X.K} (h : X.reduction_axioms B a b v) : X.parametric_family_condition B a b v := by
  obtain ⟨s, q, hs, hq, h⟩ := h
  refine fun t => ⟨s, q ^ t, hs, pow_ne_zero t hq, fun i => ?_⟩
  convert ((h i).pow t).Le_add_right s using 1 <;> ring

theorem greedy_marginal_existence {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : ∃ t, 0 < t ∧ t * g + t + g + 4 ≤ G^[6] g ∧
    2 * g + 1 ≤ G^[6] g ∧ (t : ℝ) * (1 / (g + 1)) = 2 * (g + 3) := by
  have two : g + 2 ≤ G^[1] g := hG.grows_at_least_b_plus_two g
  have four : g + 4 ≤ G^[2] g := le_trans (by omega) (hG.c_plus_8_le_C two two)
  have h : 2 * (g + 1) * (g + 3) ≤ G^[3] g := hG.entropy_subadditive (le_trans (by omega) (hG.c_plus_8_le_C two two)) (by omega)
  have h' := hG.c_plus_8_le_C (hG.c_plus_8_le_C (hG.entropy_subadditive h (hG.le_iterate_self 3 g)) (hG.up h (by norm_num))) (hG.up four (by norm_num))
  refine ⟨2 * (g + 1) * (g + 3), by positivity, h', hG.up (le_trans (by omega) (hG.c_plus_8_le_C two two)) (by norm_num), ?_⟩
  push_cast
  field_simp

variable {G G' : ℕ → ℕ}

theorem lift_le_of_bound (hL : Lift G G') (g d : ℕ) : G (G^[6] g + d) ≤ G' (g + d) := hL.le (hL.1.iterate_bound_apply_g (hL.1.c_plus_8_le_C
  (hL.1.lift_iterate_monotone le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hL.1.le_iterate_self 6 _)))) (by norm_num)

theorem lift_preserves_transcendence_height_bounds_2_2 (adj : main_inductive_step_transcendence_height_bounds_2) (hL : Lift G G') (dominance_via_pointwise_bounds : main_height_inequality_transcendence_height_bounds_2 G) : height_bound_via_transfer_transcendence_height_bounds_2 G' := by
  intro g M r N a b B e p X hd hX hab ne implies_transcendence_height_bounds_2 F _ _ y hy
  obtain ⟨t, t₀, ht, -, hε⟩ := greedy_marginal_existence hL.1 g
  obtain ⟨q, hq, sec⟩ := adj M r N _ _ B e X _ (fun j => (hd.2.1 j).1) ne (implies_transcendence_height_bounds_2 t)
  have hn : X.n ≤ g + 1 := by have := X.pair_size_bound; have := hd.1; omega
  refine (dominance_via_pointwise_bounds (G^[6] g) M r N (a * t + 1) (b * t + 1 + (X.n + 1)) B e _ X q (hd.pow t (by omega) (by omega))
    (hX.mono (by omega)) (by nlinarith) ne hq (fun i => by simpa only [map_pow] using sec i) F y hy).imp
    (eval_vanishes_monotone (lift_le_of_bound hL g _)) fun h => ?_
  rw [logHeight_aeval_pow] at h
  have t₁ : (1 : ℝ) ≤ t := Nat.one_le_cast.2 t₀
  have hb : (G (G^[6] g + finrank ℚ F) : ℝ) ≤ t * G' (g + finrank ℚ F) :=
    (Nat.cast_le.2 (lift_le_of_bound hL g _)).trans (le_mul_of_one_le_left (by positivity) t₁)
  have one : (1 / ((G^[6] g : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have hn' : (X.n : ℝ) ≤ g + 1 := by exact_mod_cast hn
  have g₀ : (0 : ℝ) ≤ g := g.cast_nonneg
  refine le_of_mul_le_mul_left (h.trans ?_) (one_pos.trans_le t₁)
  rw [mul_add (t : ℝ), mul_add (t : ℝ), ← mul_assoc, ← mul_assoc, mul_add (t : ℝ), mul_add (t : ℝ), hε]
  push_cast
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (height_discriminant_lower_bound y))
    (mul_le_mul_of_nonneg_right (by linarith) (logHeight_nonneg y))) hb

theorem lift_preserves_transcendence_height_bounds_2_3 (adj : main_inductive_step_transcendence_height_bounds_2) (hL : Lift G G') (transfer : parametric_height_inequality G) : height_bound_direct G' := by
  intro g M r N a b B e p hd hab F _ _ y hy ne implies_transcendence_height_bounds_2
  obtain ⟨t, t₀, ht, sigma_tendsto_at_top, hε⟩ := greedy_marginal_existence hL.1 g
  have g₀ : (0 : ℝ) ≤ g := g.cast_nonneg
  refine (transfer (G^[6] g) M r N B e p (a + 1 / (g + 1)) (b + 1 / (g + 1) / 2)
    (by simpa using hd.pow 1 (g' := G^[6] g) (by omega) (by omega)) (by positivity) (by positivity) F y hy ne
    fun X pos sp rel => ?_).trans ?_
  · obtain ⟨q, hq, sec⟩ := adj M r N _ _ B e X _ (fun j => (hd.2.1 j).1) (ne.imp fun l hl h => hl (sp _ h))
      (implies_transcendence_height_bounds_2 X pos sp (fun ρ h => rel ρ (poly_degree_monotone_algebraic_independence_bounding (by omega) h)) t)
    have hn : X.n ≤ g + 1 := by have := X.pair_size_bound; have := hd.1; omega
    have hn' : (X.n : ℝ) ≤ g + 1 := by exact_mod_cast hn
    refine ⟨t, _, _, q, t₀, by nlinarith, ?_, ?_, hq, sec⟩ <;> push_cast <;> linarith
  · have : (1 / ((G^[6] g : ℕ) + 1) : ℝ) ≤ 1 / (g + 1) / 2 := by
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : (g + 1) * 2 ≤ G^[6] g + 1))
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (logHeight_nonneg y)))
      (Nat.cast_le.2 (lift_le_of_bound hL g _))

end bounded_height_framework.transcendence_height_bounds
