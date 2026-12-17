import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace frame_element_existence

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem divisor_extensionality {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (φ : valuation_subring_data_reduced_basis_valuation k K → ℤ)
    (D : divisor_data k K) (h : ∀ P, φ P = D P) : divisor_data.witt_vector_curry φ = D := by
  have hφ : φ = ⇑D := funext h
  subst hφ
  have hfin : (Function.support ⇑D).Finite :=
    D.support.finite_toSet.subset fun x hx =>
      Finsupp.mem_support_iff.mpr (Function.mem_support.mp hx)
  ext P
  rw [divisor_data.finite_support_sum_eval _ hfin]

theorem valuation_product_rule_frame_element_existence (φ : F → ℤ) (hmul : ∀ a a' : F, a ≠ 0 → a' ≠ 0 → φ (a * a') = φ a + φ a')
    (h1 : φ 1 = 0) {ι : Type} (s : Finset ι) (f : ι → F) (n : ι → ℤ) (hf : ∀ j ∈ s, f j ≠ 0) :
    φ (∏ j ∈ s, f j ^ n j) = ∑ j ∈ s, n j * φ (f j) := by
  have hinv : ∀ a : F, a ≠ 0 → φ a⁻¹ = -φ a := fun a ha => by
    have := hmul a a⁻¹ ha (inv_ne_zero ha)
    rw [mul_inv_cancel₀ ha, h1] at this
    omega
  have house_pow_le_pow_house : ∀ a : F, a ≠ 0 → ∀ m : ℕ, φ (a ^ m) = m * φ a := fun a ha m => by
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, hmul _ _ (pow_ne_zero _ ha) ha, ih]
      push_cast
      ring
  have h_phi_pow : ∀ a : F, a ≠ 0 → ∀ m : ℤ, φ (a ^ m) = m * φ a := fun a ha m => by
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast, house_pow_le_pow_house a ha]
    · rw [zpow_neg, zpow_natCast, hinv _ (pow_ne_zero _ ha), house_pow_le_pow_house a ha]
      ring
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | insert j s hj ih =>
    have hj0 := hf j (Finset.mem_insert_self j s)
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hmul _ _ (zpow_ne_zero _ hj0)
        (Finset.prod_ne_zero_iff.mpr fun i hi => zpow_ne_zero _ (hs i hi)),
      h_phi_pow _ hj0, ih hs]

variable {S : galois_frame_structure L}

def bool_case_object (M : reduction_problem_data Ω F S) (β : S.dependent_pair_type) (x : valuation_subring_data_reduced_basis_valuation Ω F) : F :=
  M.par β - algebraMap Ω F (x.val (M.par β))

def frame_element_product (M : reduction_problem_data Ω F S) (E : divisor_data Ω F) (β : S.dependent_pair_type) : F :=
  ∏ x ∈ E.support.filter (fun x => M.sp x = β), bool_case_object M β x ^ (-E x)

variable [alg_closed_char_zero_with_transcendental_ext Ω F] {t : Ω} {b : ring_hom_data L t} {M : reduction_problem_data Ω F S}

theorem gen_frame_properties (k : main_prop_structure) (hB : transcendental_extension_setup L t) (X : Frame Ω F) (hM : good_model b.1 M) :
    gauss_valuation_nondegeneracy M (M.gen X)⁻¹ ∧ gauss_valuation_on_polynomials M (M.gen X)⁻¹ = X.K ∧
      ∀ i, gauss_valuation_exponent M (M.gen X)⁻¹ i = S.d i ∧ gauss_valuation_supremum M (M.gen X)⁻¹ i = M.v i (X.D (M.z i)) := by
  have hC := k.def_X
  have hG := k.loc.eval_term L Ω F t hB X b S M hM
  have hO := k.loc.cond_reduced_basis_2 L Ω F t hB X b S M hM
  have h_intro_var_56 := k.loc.skel L S
  have hK := k.to_fiber_data hB hM
  have hV := hM.tocompatible_valuation_axioms
  have det_nonzero_2 : ∀ i, X.D (M.z i) ≠ 0 := fun i => (k.loc.vertex L Ω F t hB X b S M hM i).2.2
  have kernel_nonzero : ∀ i, Nonempty (valuation_subring_data_reduced_basis_valuation L (S.K i)) := fun i => by
    have := hC.infinitely_many_valuations_2 L (S.K i)
    infer_instance
  have hv1 : ∀ β : S.dependent_pair_type, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 := fun β => by
    have := (hG β).2.1
    unfold reduction_problem_data.minimal_bound_implies_main at this
    rwa [zpow_neg_one, div_inv_eq_mul] at this
  have hg0 : ∀ β, M.gen X β ≠ 0 := fun β h => by
    have := hv1 β
    rw [h, zero_mul, map_zero] at this
    exact zero_ne_one this
  have h_v_maps_to_a : ∀ β : S.dependent_pair_type, M.v β.1 ((M.gen X)⁻¹ β) = M.v β.1 (X.D (M.z β.1)) := fun β => by
    rw [Pi.inv_apply, map_inv₀]
    exact inv_eq_of_mul_eq_one_right (by rw [← map_mul]; exact hv1 β)
  have h_subspace_bound : gauss_valuation_nondegeneracy M (M.gen X)⁻¹ := by
    refine ⟨fun β => by rw [Pi.inv_apply]; exact inv_ne_zero (hg0 β), fun β => ?_,
      fun i P P' => (h_v_maps_to_a ⟨i, P⟩).trans (h_v_maps_to_a ⟨i, P'⟩).symm, ?_⟩
    · simp only [Pi.inv_apply]
      by_cases hn : β ∈ S.count_in_N
      · rw [(hO β hn).1, inv_neg, neg_div, div_self (inv_ne_zero (hg0 β))]
        have := M.alg_map_mem_valuation_ideal hC hV β (c := -1) (by rw [Valuation.map_neg, map_one])
        rwa [map_neg, map_one] at this
      · rw [S.not_mem_ramification_iff_fixed.mp hn, div_self (inv_ne_zero (hg0 β))]
        have := M.alg_map_mem_valuation_ideal hC hV β (c := 1) (by rw [map_one])
        rwa [map_one] at this
    · refine X.K.support.finite_toSet.subset fun x hx => ?_
      simp only [Set.mem_ofPred_eq, Pi.inv_apply] at hx
      rw [x.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio (hg0 _), (hG (M.sp x)).1 x (M.over_sp_valuation x)] at hx
      exact Finsupp.mem_support_iff.mpr fun h => hx (by simp [h])
  refine ⟨h_subspace_bound, ?_, fun i => ⟨?_, ?_⟩⟩
  · unfold gauss_valuation_on_polynomials
    refine divisor_extensionality _ _ fun x => ?_
    simp only [Pi.inv_apply]
    rw [x.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio (hg0 _), (hG (M.sp x)).1 x (M.over_sp_valuation x), neg_neg]
  · obtain ⟨c, hc⟩ := hK.scale i (X.D (M.z i)) (det_nonzero_2 i)
    have hr0 : M.red i (c • X.D (M.z i)) ≠ 0 := (hV.red_ne_zero_iff_val_eq_one hc.le).mp hc
    have e : gauss_valuation_on_field_extension M (M.gen X)⁻¹ i =
        (S.X i).K + S.indicator_divisor i - property_closed_under_division L (M.red i (c • X.D (M.z i))) := by
      unfold gauss_valuation_on_field_extension
      refine divisor_extensionality _ _ fun P => ?_
      have h1 := hK.matrix_mul_2x2_entry (⟨i, P⟩ : S.dependent_pair_type) _ _ (hg0 ⟨i, P⟩) (inv_ne_zero (hg0 ⟨i, P⟩))
      rw [mul_inv_cancel₀ (hg0 _), ← map_one (algebraMap Ω F),
        hK.has_valuation_shift_embedding _ 1 one_ne_zero] at h1
      have h2 := hK.matrix_mul_2x2_entry (⟨i, P⟩ : S.dependent_pair_type) _ _ (hg0 ⟨i, P⟩) (det_nonzero_2 i)
      have h3 := hK.eq_adjoined_ideal_of_homogeneous_agreement (⟨i, P⟩ : S.dependent_pair_type) _ 1 (by rw [one_smul]; exact hv1 ⟨i, P⟩)
      have h4 := hK.eq_adjoined_ideal_of_homogeneous_agreement (⟨i, P⟩ : S.dependent_pair_type) _ c hc
      have hrf : M.scaled_reduction X (-1) (M.gen X ⟨i, P⟩) i = M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) := by
        unfold reduction_problem_data.scaled_reduction
        rw [zpow_neg_one, div_inv_eq_mul]
      have h5 := (hG ⟨i, P⟩).2.2.2
      have hn1 : M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 :=
        (hV.red_ne_zero_iff_val_eq_one (hv1 ⟨i, P⟩).le).mp (hv1 ⟨i, P⟩)
      have hsk := h_intro_var_56.2.2.1 ⟨i, P⟩
      simp only [one_smul] at h3
      change P.to_fin_conversion (M.scaled_reduction X (-1) (M.gen X ⟨i, P⟩) i / S.gen ⟨i, P⟩) = 0 at h5
      rw [hrf, P.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio hn1 hsk.1] at h5
      have submodule_base_change_4 : P.to_fin_conversion (S.gen ⟨i, P⟩) = (S.X i).K P + S.indicator_divisor i P := hsk.2
      change M.lift_to_pair_construction Ω ⟨i, P⟩ (M.gen X ⟨i, P⟩ * X.D (M.z i)) =
        P.to_fin_conversion (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i))) at h3
      change M.lift_to_pair_construction Ω ⟨i, P⟩ (X.D (M.z i)) = P.to_fin_conversion (M.red i (c • X.D (M.z i))) at h4
      rw [Pi.inv_apply, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        valuation_agrees_with hC.valuation_finite_support_3 hr0]
      omega
    unfold gauss_valuation_exponent galois_frame_structure.d
    rw [e, divisor_data.degree_sub, hC.valuation_sep L (S.K i) _ hr0, sub_zero]
  · have := kernel_nonzero i
    have e : (fun P : valuation_subring_data_reduced_basis_valuation L (S.K i) => M.v i ((M.gen X)⁻¹ ⟨i, P⟩)) =
        fun _ => M.v i (X.D (M.z i)) := funext fun P => h_v_maps_to_a ⟨i, P⟩
    unfold gauss_valuation_supremum
    rw [e]
    exact ciSup_const

theorem existence_of_frame_element (k : main_prop_structure) (hB : transcendental_extension_setup L t) (X : Frame Ω F) (hM : good_model b.1 M) (E : divisor_data Ω F)
    (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.count_in_N) : ∃ G, gauss_valuation_nondegeneracy M G ∧ gauss_valuation_on_polynomials M G = E ∧
      gauss_valuation_on_field_extension M G = M.push E ∧ (∀ i, gauss_valuation_supremum M G i = 1) ∧ ∀ β ∈ S.count_in_N, G β = 1 := by
  have hC := k.def_X
  have hK := k.to_fiber_data hB hM
  have hV := hM.tocompatible_valuation_axioms
  have co_intertwining := k.loc.coord L Ω F t hB X b S M hM
  have kernel_nonzero : ∀ i, Nonempty (valuation_subring_data_reduced_basis_valuation L (S.K i)) := fun i => by
    have := hC.infinitely_many_valuations_2 L (S.K i)
    infer_instance
  have order_neg_2 : ∀ β x, M.Over x β → x.to_fin_conversion (bool_case_object M β x) = 1 := fun β x hx => ((co_intertwining β).1 x hx).2
  have rational_in_zmultiples_implies_zero : ∀ β x, M.Over x β → bool_case_object M β x ≠ 0 := fun β x hx h => by
    have := order_neg_2 β x hx
    rw [h, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at this
    exact zero_ne_one this
  have hfv : ∀ β x, M.Over x β → M.v β.1 (bool_case_object M β x) = 1 := fun β x hx => by
    unfold bool_case_object
    rw [Valuation.map_sub_eq_of_lt_left, (co_intertwining β).2.2.1]
    rw [hV.ext, (co_intertwining β).2.2.1]
    exact ((co_intertwining β).1 x hx).1.1
  have h_lift_eq_one : ∀ β x, M.Over x β → M.lift_to_pair_construction Ω β (bool_case_object M β x) = 1 := fun β x hx => by
    rw [hK.eq_adjoined_ideal_of_homogeneous_agreement β _ 1 (by rw [one_smul]; exact hfv β x hx), one_smul]
    have hp := (co_intertwining β).2.2.1
    have hc : M.v β.1 (algebraMap Ω F (x.val (M.par β))) < 1 := by
      rw [hV.ext]
      exact ((co_intertwining β).1 x hx).1.1
    unfold bool_case_object
    rw [hV.red_sub hp.le hc.le, (hV.extend_valuation_zero _ _ hc.le).mpr hc, sub_zero]
    exact (hM.par β).2.1
  have h_submodule_zero_3 : ∀ β x y, M.Over x β → M.Over y β → y ≠ x → y.to_fin_conversion (bool_case_object M β x) = 0 := by
    intro β x y hx hy hxy
    have hξ : y.val (M.par β) ≠ x.val (M.par β) := fun e =>
      hxy (((co_intertwining β).2.1 _ ((co_intertwining β).1 x hx).1).unique ⟨hy, e⟩ ⟨hx, rfl⟩)
    have neg_varpi_le_xi : y.val (M.par β) - x.val (M.par β) ≠ 0 := sub_ne_zero.mpr hξ
    have e : bool_case_object M β x = bool_case_object M β y + algebraMap Ω F (y.val (M.par β) - x.val (M.par β)) := by
      unfold bool_case_object
      rw [map_sub]
      ring
    have hc : algebraMap Ω F (y.val (M.par β) - x.val (M.par β)) ≠ 0 := (map_ne_zero _).mpr neg_varpi_le_xi
    have hc0 := hC.trivial_on_base Ω F y _ neg_varpi_le_xi
    rw [e, y.valuation_add_eq_min_distinct hC (rational_in_zmultiples_implies_zero β y hy) hc (by rw [order_neg_2 β y hy, hc0]; norm_num),
      order_neg_2 β y hy, hc0]
    rfl
  have hmem : ∀ β x, x ∈ E.support.filter (fun x => M.sp x = β) → M.Over x β :=
    fun β x hx => Or.inl (Finset.mem_filter.mp hx).2
  have corollary_Q : ∀ β, frame_element_product M E β ≠ 0 := fun β =>
    Finset.prod_ne_zero_iff.mpr fun x hx => zpow_ne_zero _ (rational_in_zmultiples_implies_zero β x (hmem β x hx))
  have hbv : ∀ β : S.dependent_pair_type, M.v β.1 (frame_element_product M E β) = 1 := fun β => by
    unfold frame_element_product
    rw [map_prod]
    exact Finset.prod_eq_one fun x hx => by rw [map_zpow₀, hfv β x (hmem β x hx), one_zpow]
  have h_frame_product_eq_one : ∀ β ∈ S.count_in_N, frame_element_product M E β = 1 := fun β hβ => by
    unfold frame_element_product
    rw [Finset.filter_false_of_mem fun x hx h => hE x (Finsupp.mem_support_iff.mp hx)
      (by rw [h]; exact hβ),
      Finset.prod_empty]
  have h_frame_product_eq : ∀ β, frame_element_product M E (S.H_dominates_image β) = frame_element_product M E β := fun β => by
    by_cases hn : β ∈ S.count_in_N
    · rw [h_frame_product_eq_one β hn, h_frame_product_eq_one _ (S.action_membership_equiv.mpr hn)]
    · rw [S.not_mem_ramification_iff_fixed.mp hn]
  have h_third_component_7 : ∀ y : valuation_subring_data_reduced_basis_valuation Ω F, y.to_fin_conversion (frame_element_product M E (M.sp y)) = -E y := fun y => by
    unfold frame_element_product
    rw [valuation_product_rule_frame_element_existence y.to_fin_conversion (fun a a' ha ha' => hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F y a a' ha ha') (y.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio)
      _ _ _ fun x hx => rational_in_zmultiples_implies_zero _ x (hmem _ x hx)]
    rw [Finset.sum_eq_single y]
    · rw [order_neg_2 _ y (M.over_sp_valuation y), mul_one]
    · intro x hx hxy
      rw [h_submodule_zero_3 _ x y (hmem _ x hx) (M.over_sp_valuation y) (Ne.symm hxy), mul_zero]
    · intro hy
      have : E y = 0 := by
        by_contra h0
        exact hy (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h0, rfl⟩)
      rw [this, neg_zero, zero_mul]
  have h_lift_to_pair : ∀ β : S.dependent_pair_type, M.lift_to_pair_construction Ω β (frame_element_product M E β) =
      -∑ x ∈ E.support.filter (fun x => M.sp x = β), E x := fun β => by
    have h1 : M.lift_to_pair_construction Ω β 1 = 0 := by simpa using hK.has_valuation_shift_embedding β 1 one_ne_zero
    unfold frame_element_product
    rw [valuation_product_rule_frame_element_existence (M.lift_to_pair_construction Ω β) (hK.matrix_mul_2x2_entry β) h1 _ _ _ fun x hx => rational_in_zmultiples_implies_zero _ x (hmem _ x hx),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx => by rw [h_lift_eq_one β x (hmem β x hx), mul_one]
  refine ⟨frame_element_product M E, ⟨corollary_Q, fun β => ?_, fun i P P' => (hbv ⟨i, P⟩).trans (hbv ⟨i, P'⟩).symm, ?_⟩,
    ?_, ?_, fun i => ?_, h_frame_product_eq_one⟩
  · rw [h_frame_product_eq, div_self (corollary_Q β)]
    have := M.alg_map_mem_valuation_ideal hC hV β (c := 1) (by rw [map_one])
    rwa [map_one] at this
  · refine E.support.finite_toSet.subset fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx
    rw [h_third_component_7, neg_ne_zero] at hx
    exact Finsupp.mem_support_iff.mpr hx
  · unfold gauss_valuation_on_polynomials
    exact divisor_extensionality _ _ fun x => by rw [h_third_component_7, neg_neg]
  · funext i
    unfold gauss_valuation_on_field_extension reduction_problem_data.push
    congr 1
    funext P
    rw [h_lift_to_pair, neg_neg]
    unfold Finsupp.sum
    rw [Finset.sum_filter]
  · have := kernel_nonzero i
    unfold gauss_valuation_supremum
    exact (iSup_congr fun P => (hbv ⟨i, P⟩ : M.v i (frame_element_product M E ⟨i, P⟩) = 1)).trans ciSup_const

end frame_element_existence

theorem frame_element_existence : main_theorem_part_g := by
  intro k _ _ L Ω F _ _ _ _ _ _ t hB X b S M hM
  exact ⟨frame_element_existence.gen_frame_properties k hB X hM, fun E hE => frame_element_existence.existence_of_frame_element k hB X hM E hE⟩

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
