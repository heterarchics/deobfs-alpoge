import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace main_result_restatement

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]
  {S : galois_frame_structure L} {M : reduction_problem_data Ω F S}

theorem over_equiv_under_shift (x : valuation_subring_data_reduced_basis_valuation Ω F) (β : S.dependent_pair_type) : M.Over x (S.H_dominates_image β) ↔ M.Over x β := by
  unfold reduction_problem_data.Over
  rw [S.involution_is_identity]
  exact or_comm

theorem module_map_invariance (β : S.dependent_pair_type) : M.computable_with_exp_bound (S.H_dominates_image β) = M.computable_with_exp_bound β := by
  ext a
  simp only [reduction_problem_data.computable_with_exp_bound, Set.mem_ofPred_eq, over_equiv_under_shift, S.involution_is_identity]
  tauto

theorem nonempty_extension_existence_valuation_ideal_multiplicative_properties (k : main_prop_structure) (i : S.ι) : Nonempty (valuation_subring_data_reduced_basis_valuation L (S.K i)) := by
  have := k.def_X.infinitely_many_valuations_2 L (S.K i)
  infer_instance

theorem valuation_one_or_neg_one_eq_one {w : Valuation F ℝ≥0} {a : F} (ha : a ≠ 0) (h1 : w a ≤ 1) (h2 : w a⁻¹ ≤ 1) :
    w a = 1 := by
  rw [map_inv₀] at h2
  have kernel_nonzero : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w a * (w a)⁻¹ := (mul_inv_cancel₀ kernel_nonzero).symm
    _ ≤ w a * 1 := by gcongr
    _ = w a := mul_one _

theorem valuation_zero_eventually (k : main_prop_structure) {β : S.dependent_pair_type} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.computable_with_exp_bound β) (h2 : a⁻¹ ∈ M.computable_with_exp_bound β)
    (x : valuation_subring_data_reduced_basis_valuation Ω F) (hx : M.Over x β) : x.to_fin_conversion a = 0 := by
  have e1 := h1.1 x hx
  have e2 := h2.1 x hx
  rw [x.iff_le_valuation ha] at e1
  rw [x.iff_le_valuation (inv_ne_zero ha), x.valuation_inv_negates k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio ha] at e2
  omega

theorem shift_ratio_in_valuation_ring {G : S.dependent_pair_type → F} (hG : gauss_valuation_nondegeneracy M G) (β : S.dependent_pair_type) :
    G (S.H_dominates_image β) / G β ≠ 0 ∧ G (S.H_dominates_image β) / G β ∈ M.computable_with_exp_bound β ∧ (G (S.H_dominates_image β) / G β)⁻¹ ∈ M.computable_with_exp_bound β ∧
      G (S.H_dominates_image β) = G β * (G (S.H_dominates_image β) / G β) := by
  refine ⟨div_ne_zero (hG.ne _) (hG.ne _), hG.H_dominates_image β, ?_, (mul_div_cancel₀ _ (hG.ne β)).symm⟩
  have h := hG.H_dominates_image (S.H_dominates_image β)
  rw [S.involution_is_identity, module_map_invariance] at h
  rwa [inv_div]

theorem evaluation_equal_at_over_point (k : main_prop_structure) {G : S.dependent_pair_type → F} (hG : gauss_valuation_nondegeneracy M G) {x : valuation_subring_data_reduced_basis_valuation Ω F} {β : S.dependent_pair_type}
    (hx : M.Over x β) : x.to_fin_conversion (G (M.sp x)) = x.to_fin_conversion (G β) := by
  rcases hx with h | h
  · rw [h]
  · obtain ⟨hu0, hu1, hu2, hu⟩ := shift_ratio_in_valuation_ring hG β
    rw [h, hu, k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio Ω F x _ _ (hG.ne β) hu0,
      valuation_zero_eventually k hu0 hu1 hu2 x (Or.inr h), add_zero]

theorem equals_negative_evaluation {G : S.dependent_pair_type → F} (hG : gauss_valuation_nondegeneracy M G) (x : valuation_subring_data_reduced_basis_valuation Ω F) :
    gauss_valuation_on_polynomials M G x = -x.to_fin_conversion (G (M.sp x)) := by
  unfold gauss_valuation_on_polynomials
  rw [divisor_data.finite_support_sum_eval]
  exact hG.fin.subset fun y hy => by simpa using hy

theorem equals_v_at_point {G : S.dependent_pair_type → F} (hG : gauss_valuation_nondegeneracy M G) (i : S.ι) (P : valuation_subring_data_reduced_basis_valuation L (S.K i)) :
    gauss_valuation_supremum M G i = M.v i (G ⟨i, P⟩) := by
  have h : (fun P' => M.v i (G ⟨i, P'⟩)) = fun _ => M.v i (G ⟨i, P⟩) :=
    funext fun P' => hG.size i P' P
  have : Nonempty (valuation_subring_data_reduced_basis_valuation L (S.K i)) := ⟨P⟩
  show iSup _ = _
  rw [h, ciSup_const]

theorem equals_v_at_beta {G : S.dependent_pair_type → F} (hG : gauss_valuation_nondegeneracy M G) (β : S.dependent_pair_type) : gauss_valuation_supremum M G β.1 = M.v β.1 (G β) :=
  equals_v_at_point hG β.1 β.2

theorem equals_v_at_shifted_beta {G : S.dependent_pair_type → F} (hG : gauss_valuation_nondegeneracy M G) (β : S.dependent_pair_type) :
    gauss_valuation_supremum M G (S.H_dominates_image β).1 = M.v (S.H_dominates_image β).1 (G β) := by
  obtain ⟨hu0, hu1, hu2, hu⟩ := shift_ratio_in_valuation_ring hG β
  rw [equals_v_at_beta hG (S.H_dominates_image β), hu, map_mul, valuation_one_or_neg_one_eq_one hu0 hu1.2.2 hu2.2.2, mul_one]

theorem nonzero_shift_invariant_valuation_evaluation (k : main_prop_structure) {G : S.dependent_pair_type → F} (hG : gauss_valuation_nondegeneracy M G) (i : S.ι) : gauss_valuation_supremum M G i ≠ 0 := by
  obtain ⟨P⟩ := nonempty_extension_existence_valuation_ideal_multiplicative_properties k (S := S) i
  rw [equals_v_at_point hG i P]
  exact (Valuation.ne_zero_iff _).mpr (hG.ne _)

theorem valuation_vanishes_outside_specialization (k : main_prop_structure) {t : Ω} (ht : transcendental_extension_setup L t) {b : ring_hom_data L t} (hM : good_model b.1 M)
    {G : S.dependent_pair_type → F} (hG : gauss_valuation_nondegeneracy M G) {β : S.dependent_pair_type} (hβ : β ∉ S.count_in_N)
    (hs : ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, x.to_fin_conversion (G (M.sp x)) ≠ 0 → M.sp x ≠ β) : M.lift_to_pair_construction Ω β (G β) = 0 := by
  have h := k.ratio_mod_p ht hM β (hG.ne β)
  rw [if_neg hβ, add_zero] at h
  rw [← h]
  have h_le_two_s_minus_t : S.H_dominates_image β = β := by
    by_contra kernel_nonzero
    exact hβ (by simp [galois_frame_structure.count_in_N, kernel_nonzero])
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  rw [finsum_eq_if]
  split_ifs with hx
  swap
  · rfl
  have hx' : M.sp x = β := by
    rcases hx with h' | h'
    · exact h'
    · rwa [h_le_two_s_minus_t] at h'
  by_contra kernel_nonzero
  exact hs x (by rwa [hx']) hx'

theorem fiber_of_finite_set_is_finite {T : Set S.dependent_pair_type} (hT : T.Finite) (i : S.ι) :
    {P : valuation_subring_data_reduced_basis_valuation L (S.K i) | (⟨i, P⟩ : S.dependent_pair_type) ∈ T}.Finite :=
  Set.Finite.of_finite_image (f := fun P => (⟨i, P⟩ : S.dependent_pair_type))
    (hT.subset (by rintro _ ⟨P, hP, rfl⟩; exact hP)) (fun P _ Q _ h => by simpa using h)

theorem eval_eq_neg_valued_at_pair (k : main_prop_structure) {t : Ω} (ht : transcendental_extension_setup L t) {b : ring_hom_data L t} (hM : good_model b.1 M)
    {G : S.dependent_pair_type → F} (hG : gauss_valuation_nondegeneracy M G) (i : S.ι) (P : valuation_subring_data_reduced_basis_valuation L (S.K i)) :
    gauss_valuation_on_field_extension M G i P = -M.lift_to_pair_construction Ω ⟨i, P⟩ (G ⟨i, P⟩) := by
  unfold gauss_valuation_on_field_extension
  rw [divisor_data.finite_support_sum_eval]
  refine ((fiber_of_finite_set_is_finite S.count_in_N.finite_toSet i).union (fiber_of_finite_set_is_finite (hG.fin.image M.sp) i)).subset
    fun Q hQ => ?_
  simp only [Function.mem_support, ne_eq, neg_eq_zero] at hQ
  by_contra hno
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_image, Set.mem_ofPred_eq,
    not_or, not_exists, not_and] at hno
  exact hQ (valuation_vanishes_outside_specialization k ht hM hG hno.1 fun x hx homogeneous_submodule_as_span => hno.2 x hx homogeneous_submodule_as_span)

theorem eval_eq_neg_valued_at_element (k : main_prop_structure) {t : Ω} (ht : transcendental_extension_setup L t) {b : ring_hom_data L t} (hM : good_model b.1 M)
    {G : S.dependent_pair_type → F} (hG : gauss_valuation_nondegeneracy M G) (β : S.dependent_pair_type) : gauss_valuation_on_field_extension M G β.1 β.2 = -M.lift_to_pair_construction Ω β (G β) :=
  eval_eq_neg_valued_at_pair k ht hM hG β.1 β.2

theorem valuation_zero_when_unit_in_module (k : main_prop_structure) {t : Ω} (ht : transcendental_extension_setup L t) {b : ring_hom_data L t} (X : Frame Ω F)
    (hM : good_model b.1 M) (hR : valuation_subring_bundle) {γ : S.dependent_pair_type} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.computable_with_exp_bound γ)
    (h2 : a⁻¹ ∈ M.computable_with_exp_bound γ) : M.lift_to_pair_construction Ω γ a = 0 := by
  have hV := k.to_fiber_data ht hM
  have frame_derivative_formula : M.v γ.1 a = 1 := valuation_one_or_neg_one_eq_one ha h1.2.1 h2.2.1
  have hr := (hR L Ω F t ht X b S M hM).2 γ
  have g1 := ((hr.1 a).mp (hr.2.2.2 a h1).1).2
  have g2 := ((hr.1 a⁻¹).mp (hr.2.2.2 a⁻¹ h2).1).2
  have h_main_bound_4 : M.red γ.1 a ≠ 0 := fun h0 => by
    have h3 := (hM.extend_valuation_zero γ.1 a h1.2.1).mp h0
    rw [frame_derivative_formula] at h3
    exact lt_irrefl _ h3
  rw [hV.inv γ.1 a frame_derivative_formula] at g2
  rw [hV.eq_adjoined_ideal_of_homogeneous_agreement γ a 1 (by rw [one_smul]; exact frame_derivative_formula), one_smul]
  rw [γ.2.iff_le_valuation h_main_bound_4] at g1
  rw [γ.2.iff_le_valuation (inv_ne_zero h_main_bound_4), γ.2.valuation_inv_negates k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio h_main_bound_4] at g2
  omega

theorem mem_gauge_set_iff (k : main_prop_structure) {G : S.dependent_pair_type → F} (hG : gauss_valuation_nondegeneracy M G) (φ : F) :
    φ ∈ phi_set_membership M G ↔ φ ∈ bounded_element_submodule Ω (gauss_valuation_on_polynomials M G) ∧ max_normalized_valuation_ratio M G φ ≤ 1 := by
  have hn : max_normalized_valuation_ratio M G φ ≤ 1 ↔ ∀ i, M.v i φ ≤ gauss_valuation_supremum M G i := by
    unfold max_normalized_valuation_ratio
    rw [Finset.sup_le_iff]
    simp only [Finset.mem_univ, true_imp_iff]
    exact forall_congr' fun i => div_le_one₀ (pos_iff_ne_zero.mpr (nonzero_shift_invariant_valuation_evaluation k hG i))
  have hq : ∀ (i : S.ι) (g : F), g ≠ 0 → (M.v i (φ / g) ≤ 1 ↔ M.v i φ ≤ M.v i g) :=
    fun i g hg => by
      rw [map_div₀]
      exact div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hg))
  have ho : ∀ (x : valuation_subring_data_reduced_basis_valuation Ω F) (g : F), g ≠ 0 → (x.upper_tail_sup 0 (φ / g) ↔ x.upper_tail_sup (x.to_fin_conversion g) φ) :=
    fun x g hg => by
      by_cases h0 : φ = 0
      · subst h0
        simp [valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
      · rw [x.iff_le_valuation (div_ne_zero h0 hg), x.iff_le_valuation h0, x.valuation_div_subtracts k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio h0 hg]
        omega
  rw [k.def_X.valuation_ring_membership Ω F, hn]
  constructor
  · intro h
    refine ⟨fun x => ?_, fun i => ?_⟩
    · rw [equals_negative_evaluation hG, neg_neg]
      exact (ho x _ (hG.ne _)).mp ((h (M.sp x)).1 x (Or.inl rfl))
    · obtain ⟨P⟩ := nonempty_extension_existence_valuation_ideal_multiplicative_properties k (S := S) i
      rw [equals_v_at_point hG i P]
      exact (hq i _ (hG.ne _)).mp (h ⟨i, P⟩).2.1
  · rintro ⟨h1, h2⟩ β
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · have h3 := h1 x
      rw [equals_negative_evaluation hG, neg_neg, evaluation_equal_at_over_point k hG hx] at h3
      exact (ho x _ (hG.ne _)).mpr h3
    · exact (hq _ _ (hG.ne _)).mpr (equals_v_at_beta hG β ▸ h2 β.1)
    · exact (hq _ _ (hG.ne _)).mpr (equals_v_at_shifted_beta hG β ▸ h2 (S.H_dominates_image β).1)

theorem energy_vector {X : Frame Ω F} {b : Valuation Ω ℝ≥0} (k : main_prop_structure) (hMod : full_reduction_structure_axioms X b M)
    {G : S.dependent_pair_type → F} (hG : gauss_valuation_nondegeneracy M G) (W : Submodule Ω F) (hW : Module.Finite Ω W) :
    has_orthogonal_basis b (max_normalized_valuation_ratio M G) W := by
  have hc : ∀ i, ∃ c : Ω, gauss_valuation_supremum M G i = b c := fun i => by
    obtain ⟨P⟩ := nonempty_extension_existence_valuation_ideal_multiplicative_properties k (S := S) i
    rw [equals_v_at_point hG i P]
    exact hMod.group i _
  choose c hc using hc
  have hc0 : ∀ i, c i ≠ 0 := fun i h => nonzero_shift_invariant_valuation_evaluation k hG i (by rw [hc i, h, map_zero])
  let s : S.ι → F := fun i => algebraMap Ω F (c i)⁻¹
  have hs : s ≠ 0 := fun h => by
    have h3 := congrFun h S.pos.some
    simp [s, hc0] at h3
  convert hMod.dim s W hs hW using 1
  funext q
  unfold max_normalized_valuation_ratio
  congr 1
  funext i
  simp only [s, map_mul, hMod.ext, map_inv₀, hc i, div_eq_mul_inv]

end main_result_restatement

theorem main_result_restatement : main_theorem_statement_d := by
  intro k hR L Ω F _ _ _ _ _ _ t ht X b S M hM G hG
  have hV := k.to_fiber_data ht hM
  refine ⟨fun x β hx => ?_, fun β => ?_, fun i => main_result_restatement.nonzero_shift_invariant_valuation_evaluation k hG i,
    fun φ => main_result_restatement.mem_gauge_set_iff k hG φ, fun c φ => ?_,
    fun W hW => main_result_restatement.energy_vector k (k.int_valuation ht X hM) hG W hW⟩
  · rw [main_result_restatement.equals_negative_evaluation hG, main_result_restatement.evaluation_equal_at_over_point k hG hx]
  · obtain ⟨hu0, hu1, hu2, hu⟩ := main_result_restatement.shift_ratio_in_valuation_ring hG β
    refine ⟨main_result_restatement.eval_eq_neg_valued_at_element k ht hM hG β, ?_, main_result_restatement.equals_v_at_beta hG β, main_result_restatement.equals_v_at_shifted_beta hG β⟩
    have unit_factorization_cond : G (S.H_dominates_image β) / G β ∈ M.computable_with_exp_bound (S.H_dominates_image β) := by rw [main_result_restatement.module_map_invariance]; exact hu1
    have h_inv_in_o_2 : (G (S.H_dominates_image β) / G β)⁻¹ ∈ M.computable_with_exp_bound (S.H_dominates_image β) := by rw [main_result_restatement.module_map_invariance]; exact hu2
    rw [main_result_restatement.eval_eq_neg_valued_at_element k ht hM hG (S.H_dominates_image β), hu, hV.matrix_mul_2x2_entry _ _ _ (hG.ne β) hu0,
      main_result_restatement.valuation_zero_when_unit_in_module k ht X hM hR hu0 unit_factorization_cond h_inv_in_o_2, add_zero]
  · unfold max_normalized_valuation_ratio
    rw [NNReal.mul_finset_sup]
    congr 1
    funext i
    rw [hV.smul, mul_div_assoc]

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
