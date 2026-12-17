import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace prop_implication_conclusion

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def sub_2 (S : galois_frame_structure L) (I : Set S.ι) (hI : I.Nonempty) : galois_frame_structure L where
  ι := I
  fint := Fintype.ofFinite _
  K i := S.K i.1
  field i := S.field i.1
  alg i := S.alg i.1
  def_X i := S.def_X i.1
  X i := S.X i.1
  H_dominates_image := id
  pos := hI.to_subtype
  involution_is_identity _ := rfl
  fin := by simp
  other _ h := absurd rfl h

def restrict_valuation_to_subset {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (I : Set S.ι) (hI : I.Nonempty) : valuation_reduction_data_reduced_basis_valuation F (sub_2 S I hI) :=
  ⟨fun i => M.v i.1, fun i => M.red i.1, fun i => M.z i.1⟩

theorem valuation_restriction_preserves_property_valuation_restriction_to_subset {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S}
    (h : compatible_valuation_axioms b M.tovaluation_reduction_data_reduced_basis_valuation) (I : Set S.ι) (hI : I.Nonempty) : compatible_valuation_axioms b (restrict_valuation_to_subset M I hI) where
  ext i c := h.ext i.1 c
  inj _ _ e := Subtype.ext (h.inj e)
  cast_zmod_add i := h.cast_zmod_add i.1
  cast_zmod_mul i := h.cast_zmod_mul i.1
  extend_valuation_algebra_map i := h.extend_valuation_algebra_map i.1
  extend_valuation_zero i := h.extend_valuation_zero i.1
  reduced_surjective i := h.reduced_surjective i.1
  frame i := h.frame i.1

def pair_shift {S : galois_frame_structure L} (I : Set S.ι) (hI : I.Nonempty) (σ : (sub_2 S I hI).dependent_pair_type) : S.dependent_pair_type := ⟨σ.1.1, σ.2⟩

theorem sigma_map_injective {S : galois_frame_structure L} (I : Set S.ι) (hI : I.Nonempty) :
    Function.Injective (pair_shift I hI) := by
  rintro ⟨⟨i, hi⟩, P⟩ ⟨⟨i', hi'⟩, P'⟩ h
  simp only [pair_shift] at h
  obtain ⟨rfl, h⟩ := h
  try cases h
  rfl

theorem valuation_sum_formula_valuation_restriction_to_subset {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (hC : conjecture_bundle_reduced_basis_valuation)
    {g : K} (hg : g ≠ 0) :
    (property_closed_under_division k g).derivation_negativity_degree = ∑ x ∈ (hC.valuation_finite_support_3 k K g hg).toFinset, max 0 (-x.to_fin_conversion g) := by
  unfold divisor_data.derivation_negativity_degree Finsupp.sum
  have hs : (property_closed_under_division k g).support = (hC.valuation_finite_support_3 k K g hg).toFinset := by
    ext x
    simp [Finsupp.mem_support_iff, valuation_agrees_with hC.valuation_finite_support_3 hg]
  rw [hs]
  exact Finset.sum_congr rfl fun x _ => by rw [valuation_agrees_with hC.valuation_finite_support_3 hg]

theorem option_sum_bound {α γ : Type} [DecidableEq γ] (T : Finset α) (e : α → γ)
    (he : Function.Injective e) (y : γ)
    (p : Prop) [Decidable p] (v : ℤ) (frame_derivative_formula : 0 ≤ v) :
    ∑ σ ∈ T, (if y = e σ ∧ p then v else 0) ≤ if p then v else 0 := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hp : p
  · rw [if_pos hp]
    have h1 : (T.filter fun σ => y = e σ ∧ p).card ≤ 1 := Finset.card_le_one.2 fun a ha a' ha' =>
      he ((Finset.mem_filter.1 ha).2.1.symm.trans (Finset.mem_filter.1 ha').2.1)
    have h2 : ((T.filter fun σ => y = e σ ∧ p).card : ℤ) ≤ 1 := by exact_mod_cast h1
    calc ((T.filter fun σ => y = e σ ∧ p).card : ℤ) * v ≤ 1 * v :=
          mul_le_mul_of_nonneg_right h2 frame_derivative_formula
      _ = v := one_mul v
  · simp [hp]

theorem valuation_inverse_equiv_valuation_restriction_to_subset {b : Valuation Ω ℝ≥0} (hb : rank_one_valuation_extension L b) (hG : counting_bound_axioms.transcendental_valuation_characterization)
    (w : Valuation F ℝ≥0) (u : F) (l : L) : valuation_subring_condition_Frame b w ((u - card_le_pow_self Ω l)⁻¹) ↔ valuation_subring_condition_Frame b w u := by
  have hl : b (-(algebraMap L Ω l)) ≤ 1 := by rw [Valuation.map_neg]; exact hb.sum_log_terms_bounded l
  have hl' : b (algebraMap L Ω l) ≤ 1 := hb.sum_log_terms_bounded l
  constructor
  · intro h
    have h1 := ((hG L Ω F b hb w _).2 h).2.1
    rw [inv_inv] at h1
    have h2 := ((hG L Ω F b hb w _).2 h1).2.2.2 1 (algebraMap L Ω l) (by simp) hl'
    simpa [card_le_pow_self] using h2
  · intro h
    have h2 := ((hG L Ω F b hb w _).2 h).2.2.2 1 (-(algebraMap L Ω l)) (by simp) hl
    have h3 := ((hG L Ω F b hb w _).2 h2).2.1
    convert h3 using 2
    simp [card_le_pow_self, sub_eq_add_neg]

end prop_implication_conclusion

namespace prop_implication_conclusion

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem frame_element_membership (k : main_prop_structure) (hR : valuation_subring_bundle) [alg_closed_char_zero_with_transcendental_ext Ω F] {t : Ω} (ht : transcendental_extension_setup L t) (X : Frame Ω F)
    (b : ring_hom_data L t) {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} (hM : good_model b.1 M) {u : F}
    (hu : ∀ w, valuation_subring_condition_Frame b.1 w u → ∃ i, M.v i = w) (hc : ∀ c : Ω, u ≠ algebraMap Ω F c)
    (β : S.dependent_pair_type) : u ∈ M.computable_with_exp_bound β ∨ u⁻¹ ∈ M.computable_with_exp_bound β := by
  have hC : conjecture_bundle_reduced_basis_valuation := k.def_X
  have hb : rank_one_valuation_extension L b.1 := k.implies_scheme_height_bounds_3 ht b
  have hV : compatible_valuation_axioms b.1 M.tovaluation_reduction_data_reduced_basis_valuation := hM.tocompatible_valuation_axioms
  have hMod : full_reduction_structure_axioms X b.1 M := k.int_valuation ht X hM
  have hK := k.to_fiber_data ht hM
  let I : Set S.ι := {i | valuation_subring_condition_Frame b.1 (M.v i) u}
  have hI : I.Nonempty := by
    obtain ⟨n, v, -, frame_derivative_formula⟩ := k.transc_val_prop L Ω F b.1 hb u (counting_bound_axioms.not_in_base_field_implies_transcendental hc)
      (hC.derivation_negativity_degree Ω F u hc).1
    have h0 := (frame_derivative_formula (v 0)).2 ⟨0, rfl⟩
    obtain ⟨i, hi⟩ := hu (v 0) h0
    exact ⟨i, show valuation_subring_condition_Frame b.1 (M.v i) u by rw [hi]; exact h0⟩
  let cross_rel : S.ι → L := fun i => if h : ∃ l' : L, M.v i (u - card_le_pow_self Ω l') < 1 then h.choose else 0
  let bad_locus : Finset L := (insert β (insert (S.H_dominates_image β) S.count_in_N)).image (fun γ => M.ev γ u) ∪
    Finset.univ.image cross_rel
  have := hb.valuation_field_infinite
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset bad_locus
  have hul : u - card_le_pow_self Ω l ≠ 0 := fun h => hc (algebraMap L Ω l) (sub_eq_zero.1 h)
  have l_ne_one : ∀ i, M.v i (card_le_pow_self Ω l) ≤ 1 := fun i => by rw [hV.ext]; exact hb.sum_log_terms_bounded l
  have h_v_maps_to_a : ∀ i ∈ I, M.v i (u - card_le_pow_self Ω l) = 1 := by
    intro i hi
    rw [(hi (algebraMap L Ω l)).2]
    exact max_eq_left (hb.sum_log_terms_bounded l)
  have hvf : ∀ i, M.v i (u - card_le_pow_self Ω l)⁻¹ ≤ 1 := by
    intro i
    rw [map_inv₀]
    apply inv_le_one_of_one_le₀
    by_cases hi : i ∈ I
    · rw [h_v_maps_to_a i hi]
    · have hn := (k.valuation_characterization L Ω F b.1 hb (M.v i) u).1 (hV.ext i)
      have hi' : ¬(M.v i u ≤ 1 ∧ ∀ l' : L, ¬M.v i (u - card_le_pow_self Ω l') < 1) := by
        rw [← hn]; exact hi
      by_cases h1 : M.v i u ≤ 1
      · have h2 : ∃ l' : L, M.v i (u - card_le_pow_self Ω l') < 1 := by
          by_contra h3
          push Not at h3
          exact hi' ⟨h1, fun l' => not_lt.2 (h3 l')⟩
        have hli : l ≠ cross_rel i := fun e =>
          hl (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, e.symm⟩))
        have hell : M.v i (u - card_le_pow_self Ω (cross_rel i)) < 1 := by
          simp only [cross_rel, dif_pos h2]
          exact h2.choose_spec
        have e1 : u - card_le_pow_self Ω l = (u - card_le_pow_self Ω (cross_rel i)) + card_le_pow_self Ω (cross_rel i - l) := by
          simp only [card_le_pow_self, map_sub]
          ring
        have e2 : M.v i (card_le_pow_self Ω (cross_rel i - l)) = 1 := by
          rw [hV.ext]
          exact hb.const _ (sub_ne_zero.2 hli.symm)
        rw [e1, Valuation.map_add_eq_of_lt_right _ (by rw [e2]; exact hell), e2]
      · push Not at h1
        have e2 : M.v i (card_le_pow_self Ω l) < M.v i u := lt_of_le_of_lt (l_ne_one i) h1
        rw [Valuation.map_sub_eq_of_lt_left _ e2]
        exact h1.le
  set f : F := (u - card_le_pow_self Ω l)⁻¹ with hf_def
  have rational_in_zmultiples_implies_zero : f ≠ 0 := inv_ne_zero hul
  have m_v_eq_one : ∀ i ∈ I, M.v i f = 1 := fun i hi => by rw [hf_def, map_inv₀, h_v_maps_to_a i hi, inv_one]
  have degree_bound_eq_2 : ∀ i ∈ I, ∀ P : valuation_subring_data_reduced_basis_valuation L (S.K i), P.to_fin_conversion (M.red i f) < 0 → M.ev ⟨i, P⟩ u = l := by
    intro i hi P hP
    have hu1 : M.v i u ≤ 1 := le_of_eq (valuation_subring_condition_Frame.unit_determinant (show valuation_subring_condition_Frame b.1 (M.v i) u from hi))
    have hrs : M.red i (u - card_le_pow_self Ω l) = M.red i u - algebraMap L (S.K i) l := by
      rw [hV.red_sub hu1 (l_ne_one i), hV.extend_valuation_algebra_map]
    have kernel_nonzero : M.red i (u - card_le_pow_self Ω l) ≠ 0 := (hV.red_ne_zero_iff_val_eq_one (le_of_eq (h_v_maps_to_a i hi))).1 (h_v_maps_to_a i hi)
    rw [hf_def, hV.red_inv_val_eq_one (h_v_maps_to_a i hi), P.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio kernel_nonzero, hrs] at hP
    rw [hrs] at kernel_nonzero
    have independent_on_Z : P.upper_tail_sup 1 (M.red i u - algebraMap L (S.K i) l) := Or.inr (by omega)
    exact P.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx independent_on_Z
  have cone_satisfaction : ∀ i ∈ I, ∀ P : valuation_subring_data_reduced_basis_valuation L (S.K i), P.to_fin_conversion (M.red i f) < 0 →
      (⟨i, P⟩ : S.dependent_pair_type) ∉ S.count_in_N ∧ (⟨i, P⟩ : S.dependent_pair_type) ≠ β ∧ (⟨i, P⟩ : S.dependent_pair_type) ≠ S.H_dominates_image β := by
    intro i hi P hP
    have e := degree_bound_eq_2 i hi P hP
    have opaque_X_property_from_group_data : ∀ γ ∈ insert β (insert (S.H_dominates_image β) S.count_in_N), M.ev γ u ≠ l := fun γ hγ e' =>
      hl (Finset.mem_union_left _ (Finset.mem_image.2 ⟨γ, hγ, e'⟩))
    refine ⟨fun h => opaque_X_property_from_group_data _ (by simp [h]) e, fun h => opaque_X_property_from_group_data _ (by simp [h]) e,
      fun h => opaque_X_property_from_group_data _ (by simp [h]) e⟩
  let Z := (hC.valuation_finite_support_3 Ω F f rational_in_zmultiples_implies_zero).toFinset
  have fiber_count_indexed : ∀ i ∈ I, ∀ P : valuation_subring_data_reduced_basis_valuation L (S.K i), P.to_fin_conversion (M.red i f) < 0 →
      P.to_fin_conversion (M.red i f) = ∑ x ∈ Z, if M.sp x = ⟨i, P⟩ then x.to_fin_conversion f else 0 := by
    intro i hi P hP
    obtain ⟨hn, -, -⟩ := cone_satisfaction i hi P hP
    have h1 := k.ratio_mod_p ht hM ⟨i, P⟩ rational_in_zmultiples_implies_zero
    rw [if_neg hn, add_zero] at h1
    have h2 := hK.eq_adjoined_ideal_of_homogeneous_agreement ⟨i, P⟩ f 1 (by rw [one_smul]; exact m_v_eq_one i hi)
    rw [one_smul] at h2
    have h_le_two_s_minus_t : S.H_dominates_image ⟨i, P⟩ = ⟨i, P⟩ := S.not_mem_ramification_iff_fixed.1 hn
    have h3 : M.haar_measure_def ⟨i, P⟩ f = ∑ x ∈ Z, if M.Over x ⟨i, P⟩ then x.to_fin_conversion f else 0 :=
      M.multiplicity_eq_sum_over_terms hC _ rational_in_zmultiples_implies_zero
    have h4 : P.to_fin_conversion (M.red i f) = M.haar_measure_def ⟨i, P⟩ f := by
      unfold reduction_problem_data.haar_measure_def
      rw [h1, h2]
    rw [h4, h3]
    exact Finset.sum_congr rfl fun x _ => by simp only [reduction_problem_data.Over, h_le_two_s_minus_t, or_self]
  have hbound : ∀ i ∈ I, ∀ P : valuation_subring_data_reduced_basis_valuation L (S.K i), max 0 (-P.to_fin_conversion (M.red i f)) ≤
      ∑ x ∈ Z, if M.sp x = ⟨i, P⟩ ∧ ¬M.Over x β then max 0 (-x.to_fin_conversion f) else 0 := by
    intro i hi P
    by_cases hP : P.to_fin_conversion (M.red i f) < 0
    · rw [max_eq_right (by omega), fiber_count_indexed i hi P hP, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨-, h1, h2⟩ := cone_satisfaction i hi P hP
      by_cases hx : M.sp x = ⟨i, P⟩
      · have hnb : ¬M.Over x β := by
          rintro (e | e)
          · exact h1 (hx.symm.trans e)
          · exact h2 (hx.symm.trans e)
        rw [if_pos hx, if_pos ⟨hx, hnb⟩]
        exact le_max_right _ _
      · rw [if_neg hx, if_neg (fun h => hx h.1), neg_zero]
    · rw [max_eq_left (by omega)]
      exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp
  have h_solution_complete : solution_completeness b.1 (restrict_valuation_to_subset M I hI).v f := by
    intro w
    rw [valuation_inverse_equiv_valuation_restriction_to_subset hb k.valuation_characterization w u l]
    constructor
    · intro hw
      obtain ⟨i, hi⟩ := hu w hw
      exact ⟨⟨i, show valuation_subring_condition_Frame b.1 (M.v i) u by rw [hi]; exact hw⟩, hi⟩
    · rintro ⟨i, rfl⟩
      exact i.2
  have total_coeff_degree := k.degree_additivity L Ω F b.1 (sub_2 S I hI) (restrict_valuation_to_subset M I hI) hb (valuation_restriction_preserves_property_valuation_restriction_to_subset hV I hI) f h_solution_complete
  have submatrix_red_nonzero : ∀ i : (sub_2 S I hI).ι, (restrict_valuation_to_subset M I hI).red i f ≠ 0 := fun i =>
    (hV.red_ne_zero_iff_val_eq_one (le_of_eq (m_v_eq_one i.1 i.2))).1 (m_v_eq_one i.1 i.2)
  let T := (Finset.univ : Finset (sub_2 S I hI).ι).sigma fun i =>
    (hC.valuation_finite_support_3 L ((sub_2 S I hI).K i) ((restrict_valuation_to_subset M I hI).red i f) (submatrix_red_nonzero i)).toFinset
  have hsum : ∑ x ∈ Z, max 0 (-x.to_fin_conversion f) ≤
      ∑ x ∈ Z, if ¬M.Over x β then max 0 (-x.to_fin_conversion f) else 0 := by
    rw [← valuation_sum_formula_valuation_restriction_to_subset hC rational_in_zmultiples_implies_zero, total_coeff_degree]
    calc ∑ i : (sub_2 S I hI).ι, (property_closed_under_division L ((restrict_valuation_to_subset M I hI).red i f)).derivation_negativity_degree
        ≤ ∑ σ ∈ T, ∑ x ∈ Z,
            if M.sp x = pair_shift I hI σ ∧ ¬M.Over x β then max 0 (-x.to_fin_conversion f) else 0 := by
          rw [Finset.sum_sigma]
          apply Finset.sum_le_sum
          intro i _
          rw [valuation_sum_formula_valuation_restriction_to_subset hC (submatrix_red_nonzero i)]
          exact Finset.sum_le_sum fun P _ => hbound i.1 i.2 P
      _ = ∑ x ∈ Z, ∑ σ ∈ T,
            if M.sp x = pair_shift I hI σ ∧ ¬M.Over x β then max 0 (-x.to_fin_conversion f) else 0 := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun x _ =>
          option_sum_bound T (pair_shift I hI) (sigma_map_injective I hI) (M.sp x) (¬M.Over x β)
            (max 0 (-x.to_fin_conversion f)) (le_max_left _ _)
  have hnp : ∀ x, M.Over x β → x.upper_tail_sup 0 f := by
    intro x hx
    have hsplit : ∑ y ∈ Z, max 0 (-y.to_fin_conversion f) = ∑ y ∈ Z, ((if M.Over y β then max 0 (-y.to_fin_conversion f) else 0)
        + if ¬M.Over y β then max 0 (-y.to_fin_conversion f) else 0) :=
      Finset.sum_congr rfl fun y _ => by by_cases h : M.Over y β <;> simp [h]
    rw [hsplit, Finset.sum_add_distrib] at hsum
    have hnn : ∀ y ∈ Z, 0 ≤ if M.Over y β then max 0 (-y.to_fin_conversion f) else 0 := fun y _ => by
      split_ifs <;> simp
    have key := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (le_antisymm (by linarith) (Finset.sum_nonneg hnn))
    by_cases h_is_integral_17 : x ∈ Z
    · have hz := key x h_is_integral_17
      rw [if_pos hx] at hz
      exact Or.inr (by omega)
    · have : x.to_fin_conversion f = 0 := by simpa [Z] using h_is_integral_17
      exact Or.inr (by omega)
  have valuation_lt_one_2 : f ∈ M.computable_with_exp_bound β := ⟨hnp, hvf _, hvf _⟩
  obtain ⟨-, -, -, hunit⟩ := (hR L Ω F t ht X b S M hM).2 β
  obtain ⟨-, -, -, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hunit f valuation_lt_one_2
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : card_le_pow_self Ω l ∈ M.computable_with_exp_bound β := M.alg_map_mem_valuation_ideal hC hV β (hb.sum_log_terms_bounded l)
  by_cases h0 : M.ev β f = 0
  · right
    have in_transfer_frame : 1 + card_le_pow_self Ω l * f ∈ M.computable_with_exp_bound β :=
      (M.ring hC β).add_mem (M.ring hC β).one_mem ((M.ring hC β).mul_mem nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat valuation_lt_one_2)
    obtain ⟨-, -, -, eval_diophantine_fn⟩ := hunit _ in_transfer_frame
    have h_eventually_in_poly : M.ev β (1 + card_le_pow_self Ω l * f) = 1 := by
      have hr : M.red β.1 (1 + card_le_pow_self Ω l * f) =
          1 + algebraMap L (S.K β.1) l * M.red β.1 f := by
        rw [hV.cast_zmod_add _ _ _ (by simp)
          (by rw [Valuation.map_mul]; exact mul_le_one' (l_ne_one _) (hvf _)),
          hV.cast_zmod_mul _ _ _ (l_ne_one _) (hvf _), hV.extend_valuation_algebra_map, hV.red_one_eq_one]
      have independent_on_Z := (hMod.value β f valuation_lt_one_2).1
      have h1r : β.2.upper_tail_sup 1 (M.red β.1 f) := (β.2.val_eq_zero_iff_nonunit hC independent_on_Z).1 h0
      have h2 : β.2.upper_tail_sup 1 (M.red β.1 (1 + card_le_pow_self Ω l * f) - algebraMap L (S.K β.1) 1) := by
        rw [hr, map_one, add_sub_cancel_left]
        simpa using β.2.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (β.2.zero_algebraMap hC.trivial_on_base l) h1r
      exact β.2.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx h2
    have hinv := (eval_diophantine_fn.1 (by rw [h_eventually_in_poly]; exact one_ne_zero)).2
    have hu0 : u ≠ 0 := fun h => hc 0 (by rw [h, map_zero])
    have e : u⁻¹ = f * (1 + card_le_pow_self Ω l * f)⁻¹ := by
      have h1 : (u - card_le_pow_self Ω l) * f = 1 := mul_inv_cancel₀ hul
      have e1 : 1 + card_le_pow_self Ω l * f = u * f := by linear_combination -h1
      rw [e1, mul_inv, mul_left_comm, mul_inv_cancel₀ rational_in_zmultiples_implies_zero, mul_one]
    rw [e]
    exact (M.ring hC β).mul_mem valuation_lt_one_2 hinv
  · left
    have hinv := (homogeneous_form_eval_diophantine_approximation_main_2.1 h0).2
    rw [hf_def, inv_inv] at hinv
    have e : u = (u - card_le_pow_self Ω l) + card_le_pow_self Ω l := by ring
    rw [e]
    exact (M.ring hC β).add_mem hinv nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat

end prop_implication_conclusion

theorem prop_implication_conclusion : two_hypothesis_implication_to_valuation_membership := by
  intro k hR L Ω F _ _ _ _ _ _ t ht X b S M hM u hu β
  have hC : conjecture_bundle_reduced_basis_valuation := k.def_X
  have hV : compatible_valuation_axioms b.1 M.tovaluation_reduction_data_reduced_basis_valuation := hM.tocompatible_valuation_axioms
  by_cases hc : ∃ c : Ω, u = algebraMap Ω F c
  · obtain ⟨c, rfl⟩ := hc
    by_cases h1 : b.1 c ≤ 1
    · exact Or.inl (M.alg_map_mem_valuation_ideal hC hV β h1)
    · right
      rw [← map_inv₀]
      apply M.alg_map_mem_valuation_ideal hC hV β
      rw [map_inv₀]
      push Not at h1
      exact inv_le_one_of_one_le₀ h1.le
  push Not at hc
  exact prop_implication_conclusion.frame_element_membership k hR ht X b hM hu hc β

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
