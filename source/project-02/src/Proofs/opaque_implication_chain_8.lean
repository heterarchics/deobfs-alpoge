import Proofs.valuation_chart_existence
import Proofs.valuation_scaling_properties

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem opaque_implication_chain_theorem_valuation_chart_existence : valuation_implication_chain_e := by
  intro G K hI h_ideal_6 r_expression hD L Ω F _ _ _ _ _ _ t hB X b S M hM hS β hβ η hη
  have n1 := (Finset.mem_filter.mp hβ).1
  have d1 := (Finset.mem_filter.mp hβ).2
  have sk := K.skel L S
  obtain ⟨v2, e2⟩ := (sk.2.2.2.2.1 hS β n1).2 hβ
  obtain ⟨f1, f2, -, pair_four_eq_and⟩ := sk.2.2.2.1 β n1 v2
  have one_le_I1 := (sk.2.2.2.2.1 hS β n1).1.mp hβ
  have d0 : S.d (S.H_dominates_image β).1 = 0 := (hS.2 _ (S.action_membership_equiv.mpr n1)).mpr (by rwa [S.involution_is_identity])
  have tt := (pair_four_eq_and _ (S.action_membership_equiv.mpr f1)).mpr (.inr rfl)
  obtain ⟨-, -, x1, C0prime_lower_bound⟩ := K.coord L Ω F t hB X b S M hM (S.tail_span β)
  have x0 : M.v (S.H_dominates_image (S.tail_span β)).1 (M.par (S.tail_span β)) ≠ 0 := (map_ne_zero _).mpr fun h => by simp [h] at x1
  let r : ℝ≥0 := ⟨Real.exp (-η), (Real.exp_pos _).le⟩
  have poly_f : r ≠ 0 := fun h => (Real.exp_pos (-η)).ne' (congrArg NNReal.toReal h)
  have r1 : neg_log r = η := (congrArg Neg.neg (Real.log_exp _)).trans (neg_neg η)
  obtain ⟨c, c0, c1, c2⟩ := ring_hom_data.measure_density_intermediate_value hB b
    (max_lt ((valuation_pos_iff_lt_one_reduced_basis_valuation x0).mp (C0prime_lower_bound f1).1) ((valuation_pos_iff_lt_one_reduced_basis_valuation poly_f).mp (r1 ▸ hη)))
  have tuple_x : b.1 c ≠ 0 := (map_ne_zero _).mpr c0
  have mid : M.approx_condition_D b.1 (S.tail_span β) c := ⟨c2, fun _ => (le_max_left _ _).trans_lt c1⟩
  have hE : S.is_independent_set {S.tail_span β} := fun γ hγ => by
    rw [Finset.mem_singleton.mp hγ]
    exact ⟨f1, fun h => S.mem_onepoint_image_iff.mp f1 (Finset.mem_singleton.mp h)⟩
  have membership_predicate_from_set_family := Finset.mem_singleton_self (S.tail_span β)
  obtain ⟨S₁, M₁, e, new, h₁, R, hm⟩ := h_ideal_6 L Ω F t hB X b S M hM {S.tail_span β} (fun _ => c) hE fun γ hγ =>
    Finset.mem_singleton.mp hγ ▸ mid
  have ceiling_quotient_formula : S₁.H_dominates_image (e.up β) = e.up (S.H_dominates_image β) := R.keep β (fun h => f2 (Finset.mem_singleton.mp h).symm)
    fun h => one_le_I1 (Finset.mem_singleton.mp h ▸ e2)
  have degree_formula_local_embedding_approximation := (R.cut _ membership_predicate_from_set_family).2
  have m1 := (R.nodes β).mpr n1
  have double_poly_map := (R.nodes _).mpr (S.action_membership_equiv.mpr f1)
  have between_points_inequality : S₁.val (S₁.H_dominates_image (e.up β)).1 = 2 := by rw [ceiling_quotient_formula, e.fst, R.val, v2]
  obtain ⟨g1, g2, galois_factor_multiplicative, analytic_zeta_polynomial_dependence_result⟩ := (K.skel L S₁).2.2.2.1 _ m1 between_points_inequality
  have unit_shift_lemma : S₁.tail_span (e.up β) = S₁.H_dominates_image (e.up (S.H_dominates_image (S.tail_span β))) := by
    rcases (analytic_zeta_polynomial_dependence_result _ double_poly_map).mp (by rw [ceiling_quotient_formula, e.fst, e.fst, tt]) with h | h
    · exact (f2 (S.conjugation_injective (e.up.injective (h.trans ceiling_quotient_formula)))).elim
    · rw [h, S₁.involution_is_identity]
  have pair_four_eq_neg_2 : (S₁.tail_span (e.up β)).1 ≠ (e.up β).1 := by
    rw [unit_shift_lemma, degree_formula_local_embedding_approximation, e.fst]
    exact ((R.exists_independent_single_family _ membership_predicate_from_set_family).1 _).symm
  have hL : S₁.small_set_condition {(S₁.H_dominates_image (e.up β)).1} := by
    refine ⟨?_, fun γ hγ h1 h2 => S₁.other γ (S₁.mem_onepoint_image_iff.mp hγ) (h2.trans h1.symm), fun γ hγ h _ => ?_⟩
    · rintro _ rfl
      refine ⟨?_, .inr between_points_inequality⟩
      rw [ceiling_quotient_formula, e.fst, e.genus_2]
      exact (hS.1 _).2 d0
    · rcases (analytic_zeta_polynomial_dependence_result _ (S₁.action_membership_equiv.mpr hγ)).mp h with h | h <;> rw [S₁.conjugation_injective h]
      · exact pair_four_eq_neg_2
      · rw [galois_factor_multiplicative]
        exact pair_four_eq_neg_2.symm
  obtain ⟨S₂, M₂, e', h₂, p1, -, p2, two_pow_le_ack_three⟩ := hD L Ω F t hB X b S₁ M₁ h₁ _ hL
  obtain ⟨i', hi'⟩ := (p1 (e.up β).1).mp (S₁.other _ (S₁.mem_onepoint_image_iff.mp m1)).symm
  obtain ⟨β', hβ'⟩ := e'.surjective_cover _ _ hi'.symm
  have implication_chain_7 : β' ∈ S₂.count_in_N := S₂.mem_onepoint_image_iff.mpr fun h => by
    have := p2 β'
    rw [h, hβ', galois_frame_structure.next, if_pos (Set.mem_singleton _)] at this
    exact g2 this.symm
  have len : M₂.edge_length β' = M.chain_property β - neg_log (b.1 c) := by
    rw [two_pow_le_ack_three β' implication_chain_7, hβ', if_pos (Set.mem_singleton _), reduction_problem_data.chain_property, unit_shift_lemma,
      ((K.coord L Ω F t hB X b S₁ M₁ h₁ _).2.2.2 double_poly_map).2, reduction_problem_data.edge_length, reduction_problem_data.edge_length, ceiling_quotient_formula, degree_formula_local_embedding_approximation, e.fst, e.v, R.par, R.par,
      (hI L Ω F t hB X b S M hM _ c _ c0 mid (hm _ membership_predicate_from_set_family)).2.2.2 f1, reduction_problem_data.chain_property, add_sub_assoc]
    rfl
  refine ⟨S₂, M₂, h₂, β', implication_chain_7, ?_, fun a => ?_, ?_, ?_⟩
  · rw [← e'.v, ← e'.fst, hβ', e.fst, e.v]
  · rw [← e'.ord, hβ', e.ord]
  · have := (valuation_antitone_reduced_basis_valuation_3 tuple_x poly_f).mpr ((le_max_right _ _).trans c1.le)
    linarith
  · have := (valuation_pos_iff_lt_one_reduced_basis_valuation tuple_x).mpr c2
    linarith

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
