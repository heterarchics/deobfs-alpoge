import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem loc_prop_f_holds : local_prop_f_full_implication := by
  intro T h1 h2 h3 L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u ξ hξ ε hε
  obtain ⟨C, rfl⟩ := T.extended_scheme_structure_instance.family L Ω F t₀ hB X
  obtain ⟨S, M, hM, hS, -⟩ := T.extended_scheme_structure_instance.upper_range_set_is_closed L Ω F t₀ hB hg C β
  have hP : good_model_structure_scheme_height_bounds C.X β.1 M ∅ := ⟨hM, Finset.empty_subset _, fun γ => by
    obtain ⟨s, s1, s2⟩ := (h1 L Ω F t₀ hB hg C.X β S M hM hS 3).1 le_rfl γ
    exact ⟨s, s1.1, s1.2, s2⟩, by simp⟩
  obtain ⟨p0, p1⟩ := T.val.pole Ω (weight_function_sieve_bilinear_intersection_axioms β.1) s r b u 1 (fun _ => NNReal.coe_nonneg _) (by simp)
  have := h3 L Ω F t₀ hB C.X β hg s b hb r u ξ S M ∅ _ p0 hP hξ fun η hη a => by
    obtain ⟨Λ, a1, a2⟩ := T.val.valuation_coeff_decomp Ω F C.X s b hb β.1 η hη.1
    rw [hξ a η hη.1, a2]
    refine NNReal.coe_le_coe.mpr (β.1.map_sum_le (g := ⟨_, (Real.exp_pos _).le⟩) fun π _ => ?_)
    have a3 : β.1 (Λ π) ≤ 1 := by
      exact_mod_cast ((a1 π).trans_eq (h2 L Ω F t₀ hB C.X β hg s b hb 2 two_pos _ hη.1)).trans
        (NNReal.coe_le_coe.mpr hη.2.1)
    rw [map_mul]
    refine (mul_le_of_le_one_right' a3).trans (NNReal.coe_le_coe.mp ?_)
    have a_le_t_minus_invR_times_J_with_Q := (p1 _).mp le_rfl 1 le_rfl (fun _ => a) fun _ => π
    rwa [Matrix.det_unique] at a_le_t_minus_invR_times_J_with_Q
  refine ⟨S, M, ∅, hP, ?_⟩
  have g2 : (0 : ℝ) ≤ 2 * genus_2 Ω F - 2 := by
    have : (2 : ℝ) ≤ genus_2 Ω F := by exact_mod_cast hg
    linarith
  rw [add_sub_cancel_left] at this
  simpa using (mul_le_mul_of_nonneg_left this g2).trans (le_add_of_nonneg_right hε.le)

end bounded_height_framework.scheme_height_bounds.Loc
