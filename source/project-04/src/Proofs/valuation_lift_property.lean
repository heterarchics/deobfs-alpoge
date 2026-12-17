import Proofs.valuation_transcendence_3
import Proofs.conditional_eval_hom
import Proofs.valuation_subring_transcendence_3

namespace bounded_height_framework.valuation_transcendence

open MvPolynomial NumberField Height Module V.algebraic_independence_bounding transcendence_height_bounds

theorem lift_preserves_property_valuation_transcendence_3 (two : kaehler_differential_generators) {G G₁ G' : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hL : Lift G₁ G') (f_is_additive : size_bound_class.entropy_admissibility G)
    (reduce_to_single_pivot : dual_extension_main_theorem G G₁) (dominance_via_pointwise_bounds : height_bound_main_estimate G) : finite_set_height_bound_valuation_transcendence G' := by
  intro g M E ρ hM hE fin sigma_tendsto_at_top F _ _ y hy
  set d := finrank ℚ F
  obtain ⟨s, X, a, b, hX, sp, free⟩ := reduce_to_single_pivot (g + d + 2) M F y (by omega) hy.1
  have top : G^[9] s ≤ G' (g + d) := b.trans (hL.le (hL.1.iterate_bound_apply_g (i := 1) (hL.1.grows_at_least_b_plus_two _)) (by norm_num))
  have up : ∀ i, s ≤ G^[i] s := fun i => hG.le_iterate_self i s
  have hz : X.x ∈ p_adic_sequence_vanishing E ρ X.K := ⟨X.one, fun P hP => by
    by_contra h
    obtain ⟨H, H₀, H₁, H₂⟩ := f_is_additive.2.2.2.2.2.2.2.2.1 X.cone_mk s _ X.x X.T P rfl hX
      (poly_degree_monotone_algebraic_independence_bounding (by omega) (hE P hP)) h
    exact free ⟨H, H₀, poly_degree_monotone_algebraic_independence_bounding (hG.up (i := 1) le_rfl (by norm_num)) H₁, H₂ F y sp (hy.2.1 P hP)⟩,
    fun h => hy.2.2 (sp _ h)⟩
  obtain ⟨m, hm, q, hq, sec⟩ : ∃ m ≤ G^[2] s, growth_param_conditions X m := by
    rcases (by omega : X.n = 0 ∨ X.n = 1 ∨ 2 ≤ X.n) with n₀ | n₁ | n₂
    · exact ⟨0, Nat.zero_le _, 1, one_ne_zero, fun i O hO => absurd (X.regulated_empty_breakpoints_implies_top n₀ O hO.1) hO.2.1⟩
    · obtain ⟨_⟩ : Nonempty (Unique (Fin X.n)) := n₁ ▸ ⟨inferInstance⟩
      obtain ⟨σ, φ, h₁, h₂, h₃, h₄⟩ := geodesic_point_bound X two hz.2.2 fun L _ _ => (fin L).subset fun z h =>
        ⟨conditional_aeval_evaluation.preserves_unit h.1 X.one, fun P hP => h.1 P (hz.2.1 P hP), h.2⟩
      exact ⟨_, hG.entropy_subadditive (i := 1) (le_trans (by omega) (up 1)) le_rfl,
        growth_bound_from_valuation_data X f_is_additive.2.2.2.2.2.2.2.2.2.2.2 (by omega) hX h₁ h₂ h₃ h₄⟩
    · obtain ⟨m, hm, h⟩ := sigma_tendsto_at_top X n₂ hz
      exact ⟨m, hm.trans (le_trans (by omega) (up 2)), h⟩
  have one : 1 ≤ G^[2] s := le_trans (by omega) (up 2)
  have key := (dominance_via_pointwise_bounds (G^[2] s) M 1 (M + 1) m 0 (fun _ => 1) (fun _ => 0) MvPolynomial.X X q
    ⟨hG.c_plus_8_le_C (i := 1) (le_trans (by omega) (up 1)) (le_trans (by omega) (up 1)),
      fun _ => ⟨isHomogeneous_one _ _, constant_one_genericity⟩, fun i => poly_degree_monotone_algebraic_independence_bounding one (poly_variable_degree_bound i)⟩ (hX.mono (up 2)) hm
    ⟨0, by simp⟩ hq (fun i => by simpa only [aeval_X] using (sec i).valuation_singleton_case) F y sp).resolve_left
    fun h => free (eval_vanishes_monotone (hG.up (hG.iterate_bound_apply_g le_rfl) (by norm_num)) h)
  have hb : G (G^[2] s + d) ≤ G^[4] s := hG.iterate_bound_apply_g (hG.c_plus_8_le_C le_rfl (le_trans (by omega) (up 2)))
  have hb' : (G (G^[2] s + d) + G (G^[2] s + d) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast (hG.up (hG.c_plus_8_le_C hb hb) (by norm_num)).trans top
  have hε : (1 / ((G^[2] s : ℕ) + 1) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast Nat.succ_le_succ one)
  have := mul_le_mul_of_nonneg_right hε (logHeight_nonneg y)
  have := mul_le_mul_of_nonneg_right hb' (zero_le_one.trans (log_discriminant_bound_valuation_transcendence F))
  rw [show fiber_card (fun _ : Fin 1 => (1 : MvPolynomial (Fin (M + 1)) ℤ)) (fun _ => 0) y = 0 by simp [fiber_card]] at key
  simp only [aeval_X, Nat.cast_zero, zero_add, mul_zero] at key
  linarith

end bounded_height_framework.valuation_transcendence
