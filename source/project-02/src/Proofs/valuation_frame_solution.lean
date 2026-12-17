import Proofs.valuation_finitary_sum_properties

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem valuation_frame_solution_hypotheses_hold : valuation_frame_solution_existence_hypotheses := by
  intro hC h_g_in_i h_theta_transform hRK hDA hNO scalar_point_eq_zero h_intro_22
  intro L Ω F _ _ _ _ _ _ b S V hb hV
  intro f X hN h_eval_le_perturbed
  have hK : V.main_prop_structure b := hRK L Ω F b S V hb hV
  obtain ⟨sp, germ_eq_f, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, center_eq_comap_3⟩ := h_intro_22 L Ω F b S V hb hV f hN
  obtain ⟨h_factorization_11, -, -⟩ := hNO L Ω F b S V hb hV f hN
  have h_special_point_2 : ∀ β : S.dependent_pair_type, (fun x => sp x = S.H_dominates_image β ∨ sp x = S.H_dominates_image (S.H_dominates_image β)) =
      fun x => sp x = β ∨ sp x = S.H_dominates_image β := fun β => by
    funext x
    rw [S.involution_is_identity]
    exact propext or_comm
  have extended_node_to_base : ∀ β ∈ S.count_in_N, S.H_dominates_image β ≠ β := by
    intro β hβ
    unfold galois_frame_structure.count_in_N at hβ
    rw [Set.Finite.mem_toFinset] at hβ
    exact hβ
  have h_image_in_set : ∀ β ∈ S.count_in_N, S.H_dominates_image β ∈ S.count_in_N := by
    intro β hβ
    unfold galois_frame_structure.count_in_N
    rw [Set.Finite.mem_toFinset]
    show S.H_dominates_image (S.H_dominates_image β) ≠ S.H_dominates_image β
    rw [S.involution_is_identity]
    exact fun h => extended_node_to_base β hβ h.symm
  have embed_extended_into_augmented : ∀ β ∈ S.count_in_N, ∃ x ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.H_dominates_image β),
      ∃ y ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.H_dominates_image β), β.2.to_fin_conversion (V.red β.1 x) = 1 ∧
      (S.H_dominates_image β).2.to_fin_conversion (V.red (S.H_dominates_image β).1 y) = 1 ∧ ∃ c, c ≠ 0 ∧ b c < 1 ∧ x * y = algebraMap Ω F c := by
    intro β hβ
    obtain ⟨t, ht⟩ := h_eval_le_perturbed β hβ
    have hC' : (fun x => sp x = β ∨ sp x = S.H_dominates_image β) = V.height_function_structure_valuation_module_main_theorems b f β := funext fun x => propext (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat β hβ x)
    have hg2 : V.Germ b (S.H_dominates_image β) (fun x => sp x = β ∨ sp x = S.H_dominates_image β) := by
      rw [← h_special_point_2 β]
      exact germ_eq_f (S.H_dominates_image β)
    exact scalar_point_eq_zero L Ω F b S V hb hV β hβ _ t (germ_eq_f β) hg2 (by rw [hC']; exact ht)
  have hlift : ∀ β : S.dependent_pair_type, ∃ a ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.H_dominates_image β),
      β.2.to_fin_conversion (V.red β.1 a) = 1 := by
    intro β
    have hp := β.2.valuation_uniformizer_val hC.h_val_surjective
    obtain ⟨a, ha, hr, -⟩ := (germ_eq_f β).lift β.2.frame_K_of_other_place (Or.inr (by rw [hp]; norm_num))
    exact ⟨a, ha, by rw [hr]; exact hp⟩
  choose P hP1 hP2 using hlift
  choose! exp_bound_exponential_bounds_separability_subfields hX1 inverse_branch_def h_r_bound_le_qy hX2 h_bound_plus_kappa hc using embed_extended_into_augmented
  let o := Fintype.equivFin S.ι
  obtain ⟨par, hpd⟩ : ∃ par : S.dependent_pair_type → F, ∀ β, par β = if β ∈ S.count_in_N then
      (if o β.1 < o (S.H_dominates_image β).1 then exp_bound_exponential_bounds_separability_subfields β else inverse_branch_def (S.H_dominates_image β)) else P β := ⟨_, fun _ => rfl⟩
  refine ⟨sp, par,
    { tocompatible_valuation_axioms := hV
      group := fun i a => (hK.h_derivation_prop i).2 a
      shift_deriv := ?_
      is_match_at := fun β => (germ_eq_f β).is_match_at
      value := fun β a ha => (germ_eq_f β).value a ha
      lift := fun β y hy => (germ_eq_f β).lift y hy
      slope := ?_
      par := ?_
      centre := center_eq_comap_3
      count := h_factorization_11
      dim := hDA L Ω F b S V hb hV }⟩
  · intro i a h1 h2 g
    have hz := hK.valuation_subring_condition i
    have hnc := ((h_g_in_i L Ω F b hb (V.v i) (V.z i)).2 hz).2.2.1
    exact h_theta_transform L Ω F b hb (V.v i) (V.z i) a hz (hC.derivation_negativity_degree Ω F (V.z i) hnc).1 h1 h2 g
  · intro β a c c' h1 h2
    have ha : a ≠ 0 := by
      rintro rfl
      simp at h1
    refine Eq.trans ((germ_eq_f β).slope a ha) ?_
    dsimp only
    rw [hK.eq_adjoined_ideal_of_homogeneous_agreement β a c h1]
    split_ifs with hβ
    · rw [hK.eq_adjoined_ideal_of_homogeneous_agreement (S.H_dominates_image β) a c' h2]
    · rfl
  · intro β
    dsimp only
    by_cases hβ : β ∈ S.count_in_N
    · have hβ' := h_image_in_set β hβ
      have kernel_nonzero : β.1 ≠ (S.H_dominates_image β).1 := (S.other β (extended_node_to_base β hβ)).symm
      have hne' : o β.1 ≠ o (S.H_dominates_image β).1 := fun h => kernel_nonzero (o.injective h)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have e1 : par β = exp_bound_exponential_bounds_separability_subfields β := by rw [hpd, if_pos hβ, if_pos hlt]
        have e2 : par (S.H_dominates_image β) = inverse_branch_def β := by
          rw [hpd, if_pos hβ', S.involution_is_identity,  if_neg (not_lt.2 hlt.le)]
        obtain ⟨c, hc0, hc1, hxy⟩ := hc    β hβ
        refine ⟨?_, ?_, fun _ => ⟨c, hc0,  hc1, ?_⟩⟩
        · rw [e1]
          exact hX1 β hβ
        · rw [e1]
          exact hX2 β hβ
        · rw [e1, e2]
          exact hxy
      · have e1 : par β = inverse_branch_def (S.H_dominates_image β) := by rw [hpd, if_pos hβ, if_neg (not_lt.2 hlt.le)]
        have e2 : par (S.H_dominates_image β) = exp_bound_exponential_bounds_separability_subfields (S.H_dominates_image β) := by
          rw [hpd, if_pos hβ', S.involution_is_identity, if_pos       hlt]
        obtain ⟨c, hc0, hc1, hxy⟩ := hc (S.H_dominates_image     β) hβ'
        refine ⟨?_, ?_, fun _ => ⟨c, hc0, hc1,         ?_⟩⟩
        · rw [e1]
          have h := h_r_bound_le_qy (S.H_dominates_image β) hβ'
          rw [h_special_point_2 β, loc_invariance_under_shift] at h
          exact h
        · rw [e1]
          have h := h_bound_plus_kappa (S.H_dominates_image β) hβ'
          rw [S.involution_is_identity] at h
          exact h
        · rw [e1, e2, mul_comm]
          exact hxy
    · have e1 : par β = P β := by rw [hpd, if_neg hβ]
      refine ⟨?_, ?_, fun h => absurd h hβ⟩
      · rw [e1]
        exact hP1 β
      · rw [e1]
        exact hP2 β

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
