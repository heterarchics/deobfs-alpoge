import Proofs.valuation_chart_existence
import Proofs.valuation_order_reduction

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem main_result_interpolation_condition_implication : prop_implication_chain_7_valuation_chart_existence := by
  intro G K hT L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 kernel_nonzero
  have hC := G.def_X
  have hV := hM.tocompatible_valuation_axioms
  obtain ⟨f1, f2, -, pair_four_eq_and⟩ := (K.skel L S).2.2.2.1 β hβ h2
  have tt := (pair_four_eq_and _ (S.action_membership_equiv.mpr f1)).mpr (.inr rfl)
  unfold reduction_problem_data.chain_property
  generalize S.tail_span β = φ at *
  obtain ⟨c₁, weight_bound_via_dp_holds, -, e1⟩ := (hM.par β).2.2 hβ
  obtain ⟨c₂, h_level11_struct, -, e2⟩ := (hM.par φ).2.2 f1
  have eval_subst_valuation : ∀ γ, M.v γ.1 (M.par γ) = 1 := fun γ => (K.coord L Ω F t hB X b S M hM γ).2.2.1
  have nz : ∀ γ, M.par γ ≠ 0 := fun γ h => by simpa [h] using eval_subst_valuation γ
  have gl_lift_valuation_cover : ∀ γ c, M.par γ * M.par (S.H_dominates_image γ) = algebraMap Ω F c →
      M.v (S.H_dominates_image γ).1 (M.par γ) = b.1 c ∧ M.v γ.1 (M.par (S.H_dominates_image γ)) = b.1 c := fun γ c h =>
    ⟨by rw [← hV.ext (S.H_dominates_image γ).1, ← h, map_mul, eval_subst_valuation, mul_one], by rw [← hV.ext γ.1, ← h, map_mul, eval_subst_valuation, one_mul]⟩
  have one_le_I1 := S.other β (S.mem_onepoint_image_iff.mp hβ)
  have three_le_two_pow_I1 := S.other φ (S.mem_onepoint_image_iff.mp f1)
  let s : S.ι → Ω := fun i => if i = β.1 then 1 else if i = (S.H_dominates_image β).1 then c₁⁻¹ else (c₁ * c₂)⁻¹
  have s0 : ∀ i, s i ≠ 0 := fun i => by
    simp only [s]
    split_ifs
    exacts [one_ne_zero, inv_ne_zero weight_bound_via_dp_holds, inv_ne_zero (mul_ne_zero weight_bound_via_dp_holds h_level11_struct)]
  have s1 : s β.1 = 1 := if_pos rfl
  have s2 : s (S.H_dominates_image β).1 = c₁⁻¹ := (if_neg one_le_I1).trans (if_pos rfl)
  have main_theorem_chain_2_main_implication_chains : s (S.H_dominates_image φ).1 = c₁⁻¹ := tt ▸ s2
  have main_theorem_chain_3_main_implication_chains : s φ.1 = (c₁ * c₂)⁻¹ := (if_neg kernel_nonzero).trans (if_neg (tt ▸ three_le_two_pow_I1.symm))
  have a1 : M.v β.1 (M.par β)⁻¹ = b.1 (s β.1) := by rw [s1, map_inv₀, eval_subst_valuation, inv_one, map_one]
  have a2 : M.v (S.H_dominates_image β).1 (M.par β)⁻¹ = b.1 (s (S.H_dominates_image β).1) := by rw [s2, map_inv₀, map_inv₀, (gl_lift_valuation_cover β _ e1).1]
  have a3 : M.v (S.H_dominates_image φ).1 (c₁ • M.par (S.H_dominates_image φ))⁻¹ = b.1 (s (S.H_dominates_image φ).1) := by
    rw [main_theorem_chain_2_main_implication_chains, map_inv₀, map_inv₀, hV.val_smul_valuation_order_reduction, eval_subst_valuation, mul_one]
  have a_le_t_minus_invR_times_J_with_Q : M.v φ.1 (c₁ • M.par (S.H_dominates_image φ))⁻¹ = b.1 (s φ.1) := by
    rw [main_theorem_chain_3_main_implication_chains, map_inv₀, map_inv₀, hV.val_smul_valuation_order_reduction, (gl_lift_valuation_cover φ _ e2).2, map_mul]
  have ex : ∀ γ ∈ S.count_in_N, ∃ g : F, (M.v γ.1 g = b.1 (s γ.1) ∧ M.v (S.H_dominates_image γ).1 g = b.1 (s (S.H_dominates_image γ).1)) ∧
      (γ = β ∨ γ = S.H_dominates_image β → g = (M.par β)⁻¹) ∧ (γ = φ ∨ γ = S.H_dominates_image φ → g = (c₁ • M.par (S.H_dominates_image φ))⁻¹) := by
    intro γ hγ
    by_cases p1 : γ = β ∨ γ = S.H_dominates_image β
    · refine ⟨_, ?_, fun _ => rfl, fun p2 => False.elim ?_⟩
      · rcases p1 with rfl | rfl
        exacts [⟨a1, a2⟩, ⟨a2, by rwa [S.involution_is_identity]⟩]
      · rcases p1 with rfl | rfl <;> rcases p2 with h | h
        exacts [f2 h.symm, one_le_I1 (tt.symm.trans (congrArg _ h.symm)), three_le_two_pow_I1 (tt.trans (congrArg _ h)),
          f2 (S.conjugation_injective h).symm]
    by_cases p2 : γ = φ ∨ γ = S.H_dominates_image φ
    · refine ⟨_, ?_, fun h => (p1 h).elim, fun _ => rfl⟩
      rcases p2 with rfl | rfl
      exacts [⟨a_le_t_minus_invR_times_J_with_Q, a3⟩, ⟨a3, by rwa [S.involution_is_identity]⟩]
    · obtain ⟨g, hg⟩ := (hT L Ω F t hB X b S M hM γ hγ).2 _ _ (s0 γ.1) (s0 (S.H_dominates_image γ).1)
      exact ⟨g, hg, fun h => (p1 h).elim, fun h => (p2 h).elim⟩
  choose! g g1 g2 galois_factor_multiplicative using ex
  obtain ⟨r, -, r1, -⟩ := group_weight_difference S.H_dominates_image S.count_in_N (fun _ => S.action_membership_equiv.mpr) (fun γ _ => S.involution_is_identity γ)
    (fun _ => S.mem_onepoint_image_iff.mp) (fun _ => True) fun _ _ => .inl trivial
  let H : S.dependent_pair_type → F := fun γ => if γ ∈ r then g γ else g (S.H_dominates_image γ)
  have H0 : ∀ γ ∈ S.count_in_N, H (S.H_dominates_image γ) = H γ ∧ M.v γ.1 (H γ) = b.1 (s γ.1) := fun γ hγ => by
    by_cases h : γ ∈ r
    · simp only [H, if_pos h, if_neg ((r1 γ hγ).mp h), S.involution_is_identity]
      exact ⟨trivial, (g1 γ hγ).1⟩
    · simp only [H, if_neg h, if_pos (not_not.mp ((r1 γ hγ).not.mp h))]
      exact ⟨trivial, by simpa only [S.involution_is_identity] using (g1 _ (S.action_membership_equiv.mpr hγ)).2⟩
  have H1 : H β = (M.par β)⁻¹ := by
    simp only [H, g2 β hβ (.inl rfl), g2 _ (S.action_membership_equiv.mpr hβ) (.inr rfl), ite_self]
  have H2 : H φ = (c₁ • M.par (S.H_dominates_image φ))⁻¹ := by
    simp only [H, galois_factor_multiplicative φ f1 (.inl rfl), galois_factor_multiplicative _ (S.action_membership_equiv.mpr f1) (.inr rfl), ite_self]
  have inv : ∀ γ : S.dependent_pair_type, γ.2.to_fin_conversion (M.red γ.1 (M.par γ)⁻¹) = -1 := fun γ => by
    rw [hV.red_inv_val_eq_one (eval_subst_valuation γ), γ.2.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio ((hV.red_ne_zero_iff_val_eq_one (eval_subst_valuation γ).le).mp (eval_subst_valuation γ)), (hM.par γ).2.1]
  have cF : algebraMap Ω F c₁ ≠ 0 := (map_ne_zero _).mpr weight_bound_via_dp_holds
  refine ⟨s, H, s0, s1, ?_, H0, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [main_theorem_chain_3_main_implication_chains, map_inv₀, valuation_inv_reduced_basis_valuation, map_mul, log_mul_nonneg ((map_ne_zero _).mpr weight_bound_via_dp_holds) ((map_ne_zero _).mpr h_level11_struct), reduction_problem_data.edge_length,
      reduction_problem_data.edge_length, (gl_lift_valuation_cover β _ e1).1, (gl_lift_valuation_cover φ _ e2).1]
  · rw [H1, x.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio (nz β), (K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx, neg_zero]
  · rw [H2, x.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio (smul_ne_zero weight_bound_via_dp_holds (nz _)), Algebra.smul_def,
      x.valuation_algebra_map_smul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.trivial_on_base weight_bound_via_dp_holds,
      (K.clear L Ω F t hB X b S M hM _).2.1 (S.action_membership_equiv.mpr f1) x (M.over_iff_conjugation_over.mpr hx), neg_zero]
  · rw [reduction_problem_data.map_stab, s1, H1, inv_one, one_smul, inv]
  · rw [reduction_problem_data.map_stab, s2, (H0 β hβ).1, H1, inv_inv, Algebra.smul_def, ← e1, mul_comm, inv_mul_cancel_left₀ (nz β),
      (hM.par _).2.1]
  · rw [reduction_problem_data.map_stab, main_theorem_chain_2_main_implication_chains, (H0 φ f1).1, H2, inv_inv, smul_inv₀, smul_inv_smul₀ weight_bound_via_dp_holds, inv]
  · rw [reduction_problem_data.map_stab, main_theorem_chain_3_main_implication_chains, H2, inv_inv, smul_inv₀, mul_comm, mul_smul, smul_inv_smul₀ weight_bound_via_dp_holds, Algebra.smul_def, ← e2,
      mul_inv_cancel_right₀ (nz _), (hM.par _).2.1]

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
