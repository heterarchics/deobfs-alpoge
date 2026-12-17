import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem hypothesis_chain_prop_seven : local_four_hypothesis_implication := by
  intro T h1 h2 L Ω F _ _ _ _ _ _ t hB X b hg η hη
  obtain ⟨C, rfl⟩ := T.extended_scheme_structure_instance.family L Ω F t hB X
  obtain ⟨S, M, hM, hS, -⟩ := T.extended_scheme_structure_instance.upper_range_set_is_closed L Ω F t hB hg C b
  let r : ℝ≥0 := ⟨Real.exp (-η), (Real.exp_pos _).le⟩
  have poly_f : r ≠ 0 := fun h => (Real.exp_pos (-η)).ne' (congrArg NNReal.toReal h)
  have r1 : neg_log r = η := (congrArg Neg.neg (Real.log_exp _)).trans (neg_neg η)
  have co := T.loc.coord L Ω F t hB C.X b S M hM.pre
  have x0 : ∀ β, M.v (S.H_dominates_image β).1 (M.par β) ≠ 0 := fun β => (map_ne_zero _).mpr fun h => by
    have := (co β).2.2.1
    simp [h] at this
  obtain ⟨μ, c0, c1, c2⟩ := ring_hom_data.measure_density_intermediate_value hB b (max_lt ((Finset.sup_lt_iff (f := fun β => M.v (S.H_dominates_image β).1
    (M.par β)) (s := S.count_in_N) one_pos).mpr fun β h => (valuation_pos_iff_lt_one_reduced_basis_valuation (x0 β)).mp ((co β).2.2.2 h).1)
    ((valuation_pos_iff_lt_one_reduced_basis_valuation poly_f).mp (r1 ▸ hη)))
  have tuple_x : b.1 μ ≠ 0 := (map_ne_zero _).mpr c0
  obtain ⟨S₁, M₁, U, a1, a2⟩ := h1 L Ω F t hB C.X b S M hM.pre hS μ c0 c2 fun β h => not_le.mp fun h' =>
    (((Finset.le_sup (f := fun β => M.v (S.H_dominates_image β).1 (M.par β)) h).trans (le_max_left _ _)).trans_lt c1).not_ge
      ((valuation_antitone_reduced_basis_valuation_3 (x0 β) tuple_x).mp h')
  obtain ⟨S₂, M₂, E, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h2 L Ω F t hB C.X b S₁ M₁ a1 U μ c0 c2 a2
  exact ⟨S₂, M₂, E, μ, T.loc.fill L Ω F t hB C.X b S₂ M₂ a3, a_le_t_minus_invR_times_J_with_Q,
    r1 ▸ (valuation_antitone_reduced_basis_valuation_3 tuple_x poly_f).mpr ((le_max_right _ _).trans c1.le)⟩

end bounded_height_framework.scheme_height_bounds.Loc
