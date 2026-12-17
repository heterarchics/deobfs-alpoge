import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem local_prop_implication_single_result : local_single_implication_f := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM hS μ mu_is_nonzero μ1 hμ
  have sk := T.loc.skel L S
  have en : ∀ {β}, β ∈ S.two_element_finset ↔ β ∈ S.count_in_N ∧ 0 < S.d β.1 := Finset.mem_filter
  have fa : ∀ β ∈ S.two_element_finset, S.val (S.H_dominates_image β).1 = 2 ∧ S.tail_span β ∈ S.two_element_finset := fun β h => (sk.2.2.2.2.1 hS β (en.1 h).1).2 h
  have fb := fun β h => sk.2.2.2.1 β (en.1 h).1 (fa β h).1
  have d0 : ∀ β ∈ S.two_element_finset, S.d (S.H_dominates_image β).1 = 0 := fun β h =>
    (hS.2 _ (S.action_membership_equiv.mpr (en.1 h).1)).mpr (by rw [S.involution_is_identity]; exact (en.1 h).2)
  have ne : ∀ β ∈ S.two_element_finset, S.H_dominates_image β ∉ S.two_element_finset := fun β h h' => by
    have := (en.1 h').2
    rw [d0 β h] at this
    exact lt_irrefl _ this
  obtain ⟨E, weighted_finsupp_sum_def, E2, -, -⟩ := group_weight_difference S.tail_span S.two_element_finset (fun β h => (fa β h).2) (fun β h => (fb β h).2.2.1)
    (fun β h => (fb β h).2.1) (fun _ => True) fun _ _ => .inl trivial
  have hE : S.is_independent_set E := fun β h => ⟨(en.1 (weighted_finsupp_sum_def h)).1, fun h' => ne β (weighted_finsupp_sum_def h) (weighted_finsupp_sum_def h')⟩
  have μb : b.1 μ ≠ 0 := (map_ne_zero _).mpr mu_is_nonzero
  have mid : ∀ β ∈ E, M.approx_condition_D b.1 β μ := fun β h => ⟨μ1, fun hn => by
    have x1 := (T.loc.coord L Ω F t hB X b S M hM β).2.2.1
    have x0 : M.v (S.H_dominates_image β).1 (M.par β) ≠ 0 := (map_ne_zero _).mpr fun h => by simp [h] at x1
    exact not_le.mp fun h' => (hμ β hn).not_ge ((valuation_antitone_reduced_basis_valuation_3 x0 μb).mpr h')⟩
  obtain ⟨S₁, M₁, e, new, h₁, R, hm⟩ := T.extended_scheme_structure_instance.insert L Ω F t hB X b S M hM E (fun _ => μ) hE mid
  obtain ⟨r1, -, r2⟩ := T.extended_scheme_structure_instance.refined L Ω F S S₁ M M₁ e E new hE R
  have s1 := T.loc.skel L S₁
  let U : Set S₁.ι := e.ι '' {i | S.d i = 0}
  have independent_set_extension_defect_element : ∀ β : S.dependent_pair_type, (e.up β).1 ∈ U ↔ S.d β.1 = 0 := fun β => by
    rw [e.fst]
    exact e.ι.injective.mem_set_image
  have derivation_integrality : ∀ β ∈ E, new β ∉ U := fun β h ⟨i, _, hi⟩ => (R.exists_independent_single_family β h).1 i hi
  have one_then_delta : ∀ β : S.dependent_pair_type, S₁.d (e.up β).1 = S.d β.1 := fun β => by rw [e.fst, r1]
  have valuation_integrality_bounds_2 : ∀ β ∈ S.two_element_finset, (e.up β).1 ∉ U := fun β h h' => (en.1 h).2.ne' ((independent_set_extension_defect_element β).1 h')
  have ceiling_quotient_formula : ∀ β ∈ S.two_element_finset, β ∉ E → S₁.H_dominates_image (e.up β) = e.up (S.H_dominates_image β) := fun β h h' =>
    R.keep β h' fun h'' => ne β h (weighted_finsupp_sum_def h'')
  have unit_shift_lemma : ∀ β ∈ S.two_element_finset, β ∉ E → S₁.tail_span (e.up β) = S₁.H_dominates_image (e.up (S.H_dominates_image (S.tail_span β))) ∧
      S₁.tail_span (S₁.H_dominates_image (e.up (S.H_dominates_image (S.tail_span β)))) = e.up β := fun β h h' => by
    obtain ⟨f1, f2, -, pair_four_eq_and⟩ := fb β h
    have tt := (pair_four_eq_and _ (S.action_membership_equiv.mpr f1)).mpr (.inr rfl)
    have between_points_inequality : S₁.val (S₁.H_dominates_image (e.up β)).1 = 2 := by rw [ceiling_quotient_formula β h h', e.fst, R.val, (fa β h).1]
    obtain ⟨-, -, galois_factor_multiplicative, analytic_zeta_polynomial_dependence_result⟩ := s1.2.2.2.1 _ ((R.nodes β).mpr (en.1 h).1) between_points_inequality
    have : S₁.tail_span (e.up β) = S₁.H_dominates_image (e.up (S.H_dominates_image (S.tail_span β))) := by
      rcases (analytic_zeta_polynomial_dependence_result _ ((R.nodes _).mpr (S.action_membership_equiv.mpr f1))).mp (by rw [ceiling_quotient_formula β h h', e.fst, e.fst, tt]) with h2 | h2
      · exact (f2 (S.conjugation_injective (e.up.injective (h2.trans (ceiling_quotient_formula β h h'))))).elim
      · rw [h2, S₁.involution_is_identity]
    exact ⟨this, this ▸ galois_factor_multiplicative⟩
  have lift_to_zmod_p_pow : ∀ β ∈ S.two_element_finset, β ∉ E → S.tail_span β ∈ E := fun β h h' => by
    by_contra h2
    exact h' ((E2 β h).mpr h2)
  have cs : ∀ γ ∈ S₁.count_in_N, γ.1 ∉ U → (∃ β ∈ S.two_element_finset, γ = e.up β) ∨
      ∃ β ∈ E, γ.1 = new β ∧ (γ = S₁.H_dominates_image (e.up β) ∨ γ = S₁.H_dominates_image (e.up (S.H_dominates_image β))) := fun γ hγ h => by
    rcases R.all γ.1 with ⟨i, hi⟩ | ⟨β, hβ, hi⟩
    · obtain ⟨β, rfl⟩ := e.surjective_cover γ i hi.symm
      exact .inl ⟨β, en.2 ⟨(R.nodes β).mp hγ, (hS.1 _).1.lt_of_ne' fun h' => h ((independent_set_extension_defect_element β).2 h')⟩, rfl⟩
    · exact .inr ⟨β, hβ, hi.symm, ((r2 β hβ).2 γ hγ).mp hi.symm⟩
  have two : ∀ i ∈ U, genus_2 L (S₁.K i) = 0 ∧ S₁.val i = 2 := by
    rintro _ ⟨i, hi, rfl⟩
    have g_at_base := (hS.1 i).2 hi
    have := sk.1 i
    rw [hi, g_at_base] at this
    rw [e.genus_2, R.val]
    exact ⟨g_at_base, by omega⟩
  have alt : ∀ γ ∈ S₁.count_in_N, γ.1 ∉ U → (S₁.d γ.1 = 0 ↔ 0 < S₁.d (S₁.next U γ).1) := fun γ hγ h => by
    rcases cs γ hγ h with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, rfl | rfl⟩
    · refine iff_of_false (by rw [one_then_delta]; exact (en.1 hβ).2.ne') (not_lt.mpr (le_of_eq ?_))
      by_cases h' : β ∈ E
      · rw [galois_frame_structure.next, if_neg (by rw [(R.cut β h').1]; exact derivation_integrality β h'), (R.cut β h').1, (r2 β h').1]
      · rw [galois_frame_structure.next, if_pos (by rw [ceiling_quotient_formula β hβ h']; exact (independent_set_extension_defect_element _).2 (d0 β hβ)), (unit_shift_lemma β hβ h').1,
          (R.cut _ (lift_to_zmod_p_pow β hβ h')).2, (r2 _ (lift_to_zmod_p_pow β hβ h')).1]
    · refine iff_of_true (by rw [hi, (r2 β hβ).1]) ?_
      rw [galois_frame_structure.next, S₁.involution_is_identity, if_neg (valuation_integrality_bounds_2 β (weighted_finsupp_sum_def hβ)), one_then_delta]
      exact (en.1 (weighted_finsupp_sum_def hβ)).2
    · refine iff_of_true (by rw [hi, (r2 β hβ).1]) ?_
      have := (unit_shift_lemma _ (fa β (weighted_finsupp_sum_def hβ)).2 ((E2 β (weighted_finsupp_sum_def hβ)).mp hβ)).2
      rw [(fb β (weighted_finsupp_sum_def hβ)).2.2.1] at this
      rw [galois_frame_structure.next, S₁.involution_is_identity, if_pos ((independent_set_extension_defect_element _).2 (d0 β (weighted_finsupp_sum_def hβ))), this, one_then_delta]
      exact (en.1 (fa β (weighted_finsupp_sum_def hβ)).2).2
  have aeval_intertwining : S₁.degree_nonneg_condition := fun i => by
    rcases R.all i with ⟨j, rfl⟩ | ⟨β, hβ, rfl⟩
    · rw [r1, e.genus_2]
      exact hS.1 j
    · exact ⟨(r2 β hβ).1.ge, fun _ => (R.exists_independent_single_family β hβ).2.1⟩
  have ap : S₁.eventually_proj_converges U := by
    rintro γ hγ ⟨i, hi, hi'⟩
    obtain ⟨β, rfl⟩ := e.surjective_cover γ i hi'.symm
    have n1 := (R.nodes β).mp hγ
    have one_le_I1 : S.H_dominates_image β ∈ S.two_element_finset := en.2 ⟨S.action_membership_equiv.mpr n1, (hS.2 β n1).mp ((independent_set_extension_defect_element β).1 ⟨i, hi, hi'⟩)⟩
    by_cases h' : S.H_dominates_image β ∈ E
    · have := (R.cut _ h').2
      rw [S.involution_is_identity] at this
      rw [this]
      exact derivation_integrality _ h'
    · have := ceiling_quotient_formula _ one_le_I1 h'
      rw [S.involution_is_identity] at this
      rw [← this, S₁.involution_is_identity]
      exact valuation_integrality_bounds_2 _ one_le_I1
  refine ⟨S₁, M₁, U, h₁, ⟨fun i h => ⟨(two i h).1, .inr (two i h).2⟩, ap, fun γ hγ h _ h' => ?_⟩,
    fun i h => (two i h).2, aeval_intertwining, alt, fun γ hγ γ' hγ' kernel_nonzero h1 h2 h3 => ?_, fun γ hγ => ?_⟩
  · have := alt γ hγ fun h2 => ap γ hγ h2 h
    rw [galois_frame_structure.next, if_pos h, h'] at this
    rcases (aeval_intertwining γ.1).1.lt_or_eq with h3 | h3
    · exact h3.ne' (this.mpr h3)
    · exact (this.mp h3.symm).ne h3
  · rcases cs γ hγ h2 with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, h4⟩
    · exact ((en.1 hβ).2.ne' (one_then_delta β ▸ h3)).elim
    · have a1 := valuation_integrality_bounds_2 β (weighted_finsupp_sum_def hβ)
      have a2 := (independent_set_extension_defect_element _).2 (d0 β (weighted_finsupp_sum_def hβ))
      rcases ((r2 β hβ).2 γ' hγ').mp (h1 ▸ hi) with h5 | h5 <;> rcases h4 with h4 | h4
      · exact (kernel_nonzero (h4.trans h5.symm)).elim
      · rw [h4, h5, S₁.involution_is_identity, S₁.involution_is_identity]
        exact iff_of_true a2 a1
      · rw [h4, h5, S₁.involution_is_identity, S₁.involution_is_identity]
        exact iff_of_false a1 (not_not.mpr a2)
      · exact (kernel_nonzero (h4.trans h5.symm)).elim
  · obtain ⟨n1, shift_two_2⟩ := Finset.mem_filter.mp hγ
    have hU : γ.1 ∉ U := by
      rintro ⟨i, hi, hi'⟩
      rw [← hi', r1, hi] at shift_two_2
      exact lt_irrefl _ shift_two_2
    rcases cs γ n1 hU with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, -⟩
    · by_cases h' : β ∈ E
      · rw [if_neg (by rw [(R.cut β h').1]; exact derivation_integrality β h'), reduction_problem_data.edge_length, (R.cut β h').1, R.par]
        have := (hm β h').1.val_quotient_sub_eq_max mu_is_nonzero 0
        rw [map_zero, sub_zero, map_zero] at this
        rw [this, max_eq_left zero_le]
      · rw [if_pos (by rw [ceiling_quotient_formula β hβ h']; exact (independent_set_extension_defect_element _).2 (d0 β hβ)), reduction_problem_data.edge_length, ceiling_quotient_formula β hβ h', e.fst, e.v, R.par]
        exact hμ β (en.1 hβ).1
    · rw [hi, (r2 β hβ).1] at shift_two_2
      exact (lt_irrefl _ shift_two_2).elim

end bounded_height_framework.scheme_height_bounds.Loc
