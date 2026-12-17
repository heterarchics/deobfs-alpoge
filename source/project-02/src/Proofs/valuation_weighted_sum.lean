import Proofs.valuation_log_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace artin_l_frobenius

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : galois_frame_structure L} [alg_closed_char_zero_with_transcendental_ext Ω F] {t : Ω}

theorem unit_valuation_and_bond (k : main_prop_structure) (l : hyperelliptic_data_bundle) (ht : transcendental_extension_setup L t) (X : Frame Ω F) {b : ring_hom_data L t} {M : reduction_problem_data Ω F S}
    (hM : good_model b.1 M) {β : S.dependent_pair_type} {x : valuation_subring_data_reduced_basis_valuation Ω F} (hx : M.Over x β) {u : F} (h0 : u ≠ 0) (hu : u ∈ M.computable_with_exp_bound β)
    (hu' : u⁻¹ ∈ M.computable_with_exp_bound β) : x.to_fin_conversion u = 0 ∧ b.1 (x.val u) = 1 := by
  obtain ⟨r1, -, -, r2⟩ := (l.rings L Ω F t ht X b S M hM).1 x
  obtain ⟨h1, h2⟩ := (r1 _).1 (r2 β hx u hu).1
  obtain ⟨h3, h4⟩ := (r1 _).1 (r2 β hx _ hu').1
  rw [x.iff_le_valuation (inv_ne_zero h0), x.valuation_inv_negates k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio h0] at h3
  have h5 : x.to_fin_conversion u = 0 := by
    rw [x.iff_le_valuation h0] at h1
    omega
  rw [x.val_inverse k.def_X h0 h5, map_inv₀] at h4
  have reduction_coordinate_height_dichotomy : b.1 (x.val u) ≠ 0 := (map_ne_zero _).2 ((x.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series k.def_X h0 h1).2 h5)
  exact ⟨h5, le_antisymm h2 ((inv_le_one₀ (pos_iff_ne_zero.2 reduction_coordinate_height_dichotomy)).1 h4)⟩

def weight_nnratio (M : reduction_problem_data Ω F S) (b : Valuation Ω ℝ≥0) (G G' : S.dependent_pair_type → F) (σ σ' : F) (β : S.dependent_pair_type) : ℝ :=
  ∑ x ∈ (property_closed_under_division Ω σ + gauss_valuation_on_polynomials M G).support with M.sp x = β,
    (property_closed_under_division Ω σ + gauss_valuation_on_polynomials M G) x * neg_log (b (x.val (σ' / G' (M.sp x)))) -
      neg_log (M.v β.1 σ' / gauss_valuation_supremum M G' β.1) * M.lift_to_pair_construction Ω β (σ / G β)

variable (k : main_prop_structure) (l : hyperelliptic_data_bundle) (ht : transcendental_extension_setup L t) (X : Frame Ω F) {b : ring_hom_data L t} {M : reduction_problem_data Ω F S}
  (hM : good_model b.1 M) {G G' : S.dependent_pair_type → F} {σ σ' : F} (hG : gauss_valuation_nondegeneracy M G) (hG' : gauss_valuation_nondegeneracy M G') (hσ : σ ≠ 0) (hσ' : σ' ≠ 0)
include k l ht X hM hG hσ

theorem over_coefficient_identity {β : S.dependent_pair_type} {x : valuation_subring_data_reduced_basis_valuation Ω F} (hx : M.Over x β) : x.to_fin_conversion (σ / G β) = (property_closed_under_division Ω σ + gauss_valuation_on_polynomials M G) x := by
  rw [x.valuation_div_subtracts k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio hσ (hG.ne β), Finsupp.add_apply, valuation_agrees_with k.def_X.valuation_finite_support_3 hσ,
    (l.one L Ω F t ht X b S M hM G hG).1 x β hx, sub_eq_add_neg]

theorem sum_phi (T : ∀ i, Finset (valuation_subring_data_reduced_basis_valuation L (S.K i)))
    (h1 : ∀ x ∈ (property_closed_under_division Ω σ + gauss_valuation_on_polynomials M G).support, M.sp x ∈ Finset.univ.sigma T)
    (h2 : ∀ i P, M.lift_to_pair_construction Ω ⟨i, P⟩ (σ / G ⟨i, P⟩) ≠ 0 → P ∈ T i) :
    ∑ β ∈ Finset.univ.sigma T, weight_nnratio M b.1 G G' σ σ' β =
      (property_closed_under_division Ω σ + gauss_valuation_on_polynomials M G).sum (fun x j => j * neg_log (b.1 (x.val (σ' / G' (M.sp x))))) -
        ∑ i, neg_log (M.v i σ' / gauss_valuation_supremum M G' i) * gauss_valuation_exponent M G i := by
  unfold weight_nnratio
  rw [Finset.sum_sub_distrib, Finset.sum_fiberwise_of_maps_to h1, Finset.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (((l.deg L Ω F t ht X b S M hM G hG).2.1 σ hσ i).2), finsum_eq_sum_of_support_subset (s := T i) _
    fun P hP => h2 i P hP]
  simp [Finset.mul_sum]

include hG' hσ'

theorem bilinear_form_split (hd : ∀ x, (property_closed_under_division Ω σ + gauss_valuation_on_polynomials M G) x = 0 ∨ (property_closed_under_division Ω σ' + gauss_valuation_on_polynomials M G') x = 0) (β : S.dependent_pair_type) :
    bilinear_valuation_defect M b.1 β (σ / G β) (σ' / G' β) =
      weight_nnratio M b.1 G G' σ σ' β + if β ∈ S.count_in_N then weight_nnratio M b.1 G G' σ σ' (S.H_dominates_image β) else 0 := by
  have hV := k.to_fiber_data ht hM
  obtain ⟨-, g2, -⟩ := l.one L Ω F t ht X b S M hM G hG
  obtain ⟨-, h_mul_le_mul_19, -⟩ := l.one L Ω F t ht X b S M hM G' hG'
  have h1 : ∑ᶠ (x) (_ : M.Over x β), (x.to_fin_conversion (σ / G β) : ℝ) * neg_log (b.1 (x.val (σ' / G' β))) =
      ∑ x ∈ (property_closed_under_division Ω σ + gauss_valuation_on_polynomials M G).support with M.Over x β,
        (property_closed_under_division Ω σ + gauss_valuation_on_polynomials M G) x * neg_log (b.1 (x.val (σ' / G' (M.sp x)))) := by
    rw [finsum_cond_eq_sum_of_cond_iff _ (p := fun x => M.Over x β)
      (t := (property_closed_under_division Ω σ + gauss_valuation_on_polynomials M G).support.filter fun x => M.Over x β)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hx1, hx⟩ := Finset.mem_filter.1 hx
      have h0 := (hd x).resolve_left (Finsupp.mem_support_iff.1 hx1)
      rw [over_coefficient_identity k l ht X hM hG hσ hx]
      rcases hx with h | h
      · rw [h]
      · have hx : M.Over x β := Or.inr h
        have hA := lead_is_additive_valuation k.def_X b.1 x
        obtain ⟨u1, primrec_snd_unpair⟩ := unit_valuation_and_bond k l ht X hM hx (div_ne_zero (hG'.ne _) (hG'.ne _)) (hG'.H_dominates_image β) (by
          have := hG'.H_dominates_image (S.H_dominates_image β)
          rwa [S.involution_is_identity, M.module_map_invariance, ← inv_div] at this)
        have witt_vector_generator_root_height_bounds_3_2 := hA.property_closed_under_division (hG'.ne (S.H_dominates_image β)) (hG'.ne β)
        rw [lead_at_zero_exponent _ u1, primrec_snd_unpair, valuation_one_eq_zero_reduced_basis_valuation] at witt_vector_generator_root_height_bounds_3_2
        rw [← lead_at_zero_exponent _ ((over_coefficient_identity k l ht X hM hG' hσ' hx).trans h0),
          ← lead_at_zero_exponent _ ((over_coefficient_identity k l ht X hM hG' hσ' (M.over_sp_valuation x)).trans h0), hA.property_closed_under_division hσ' (hG'.ne _),
          hA.property_closed_under_division hσ' (hG'.ne _), h]
        congr 1
        linarith
    · intro x hx
      refine ⟨fun h => Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 fun h0 => hx ?_, h⟩,
        fun h => (Finset.mem_filter.1 h).2⟩
      simp [over_coefficient_identity k l ht X hM hG hσ h, h0]
  unfold bilinear_valuation_defect weight_nnratio
  rw [h1, map_div₀, map_div₀, ← (h_mul_le_mul_19 β).2.2.1, ← (h_mul_le_mul_19 β).2.2.2]
  by_cases hβ : β ∈ S.count_in_N
  · have group_action_jet_smoothness : is_logarithm_like fun a => (M.lift_to_pair_construction Ω (S.H_dominates_image β) a : ℝ) := fun a a' ha ha' => by simp [hV.matrix_mul_2x2_entry _ a a' ha ha']
    have h2 : (M.lift_to_pair_construction Ω (S.H_dominates_image β) (σ / G β) : ℝ) = M.lift_to_pair_construction Ω (S.H_dominates_image β) (σ / G (S.H_dominates_image β)) := by
      have e1 := group_action_jet_smoothness.property_closed_under_division hσ (hG.ne β)
      have e2 := group_action_jet_smoothness.property_closed_under_division hσ (hG.ne (S.H_dominates_image β))
      have eval_one_neg_three_sum_twelve := neg_injective ((g2 β).2.1.symm.trans (g2 (S.H_dominates_image β)).1)
      rw [e1, e2, eval_one_neg_three_sum_twelve]
    rw [if_pos hβ, if_pos hβ, h2]
    rw [show ((property_closed_under_division Ω σ + gauss_valuation_on_polynomials M G).support.filter fun x => M.Over x β) =
      ((property_closed_under_division Ω σ + gauss_valuation_on_polynomials M G).support.filter fun x => M.sp x = β) ∪
        (property_closed_under_division Ω σ + gauss_valuation_on_polynomials M G).support.filter fun x => M.sp x = S.H_dominates_image β by
          ext x; simp only [Finset.mem_filter, Finset.mem_union]; exact and_or_left,
      Finset.sum_union (Finset.disjoint_filter.2 fun x _ h h' => S.mem_onepoint_image_iff.1 hβ                 (h'.symm.trans h))]
    ring
  · rw [if_neg hβ, if_neg hβ]
    simp only [reduction_problem_data.Over, S.not_mem_ramification_iff_fixed.1 hβ, or_self]
    ring

end artin_l_frobenius

theorem inter_instance_exists : inter_implication_g := by
  intro k l hS L Ω F _ _ _ _ _ _ t ht X b S M hM G G' σ σ' hG hG' hσ hσ' hd
  let T₀ : Finset S.dependent_pair_type := S.count_in_N ∪ ((property_closed_under_division Ω σ + gauss_valuation_on_polynomials M G).support ∪ (property_closed_under_division Ω σ' + gauss_valuation_on_polynomials M G').support).image M.sp
  let T : ∀ i, Finset (valuation_subring_data_reduced_basis_valuation L (S.K i)) := fun i => T₀.preimage (fun P => (⟨i, P⟩ : S.dependent_pair_type))
    (sigma_mk_injective (β := fun i => valuation_subring_data_reduced_basis_valuation L (S.K i))).injOn ∪
    (((l.deg L Ω F t ht X b S M hM G hG).2.1 σ hσ i).1.toFinset ∪
      ((l.deg L Ω F t ht X b S M hM G' hG').2.1 σ' hσ' i).1.toFinset)
  have hT : T₀ ⊆ Finset.univ.sigma T := fun β hβ =>
    Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_preimage.2 hβ)⟩
  have e1 := artin_l_frobenius.sum_phi (G' := G') (σ' := σ') k l ht X hM hG hσ T
    (fun x hx => hT (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx))))
    fun i P h => Finset.mem_union_right _ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 h))
  have e2 := artin_l_frobenius.sum_phi (G' := G) (σ' := σ) k l ht X hM hG' hσ' T
    (fun x hx => hT (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hx))))
    fun i P h => Finset.mem_union_right _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 h))
  have eval_one_neg_three_sum_twelve : ∀ β, _ := fun β => ((artin_l_frobenius.bilinear_form_split k l ht X hM hG hG' hσ hσ' hd β).symm.trans
    (hS L Ω F t ht X b S M hM β _ _ (div_ne_zero hσ (hG.ne β)) (div_ne_zero hσ' (hG'.ne β)) fun x hx => by
      rw [artin_l_frobenius.over_coefficient_identity k l ht X hM hG hσ hx, artin_l_frobenius.over_coefficient_identity k l ht X hM hG' hσ' hx]
      exact hd x)).trans (artin_l_frobenius.bilinear_form_split k l ht X hM hG' hG hσ' hσ (fun x => (hd x).symm) β)
  have eval_one_plus_three_sum_twelve : ∑ β ∈ Finset.univ.sigma T, (artin_l_frobenius.weight_nnratio M b.1 G G' σ σ' β - artin_l_frobenius.weight_nnratio M b.1 G' G σ' σ β) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_union_left.trans hT) fun β _ hβ => by
      have := eval_one_neg_three_sum_twelve β
      rw [if_neg hβ, if_neg hβ] at this
      linarith]
    have h1 := S.sum_reindex_eq fun β => artin_l_frobenius.weight_nnratio M b.1 G G' σ σ' β - artin_l_frobenius.weight_nnratio M b.1 G' G σ' σ β
    have h2 : ∑ β ∈ S.count_in_N, ((artin_l_frobenius.weight_nnratio M b.1 G G' σ σ' β - artin_l_frobenius.weight_nnratio M b.1 G' G σ' σ β) +
        (artin_l_frobenius.weight_nnratio M b.1 G G' σ σ' (S.H_dominates_image β) - artin_l_frobenius.weight_nnratio M b.1 G' G σ' σ (S.H_dominates_image β))) = 0 :=
      Finset.sum_eq_zero fun β hβ => by
        have := eval_one_neg_three_sum_twelve β
        rw [if_pos hβ, if_pos hβ] at this
        linarith
    rw [Finset.sum_add_distrib, h1] at h2
    linarith
  rw [Finset.sum_sub_distrib, e1, e2] at eval_one_plus_three_sum_twelve
  unfold row_update_pair
  linarith

end bounded_height_framework.scheme_height_bounds.Inter
