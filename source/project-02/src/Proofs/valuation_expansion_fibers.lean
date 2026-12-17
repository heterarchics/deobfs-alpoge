import Proofs.valuation_log_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace branch_data

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : galois_frame_structure L}

theorem transition_sum_vanishes {g : F → ℝ} (h : is_logarithm_like g) {e : Ω} {z u : F} (k : ℤ) (m : Ω →₀ ℤ) (he : e ≠ 0) (hz : z ≠ 0)
    (hm : ∀ ξ ∈ m.support, z - algebraMap Ω F ξ ≠ 0) (hu : u ≠ 0) :
    g (e • (z ^ k * m.prod (fun ξ j => (z - algebraMap Ω F ξ) ^ j) * u)) =
      g (algebraMap Ω F e) + k * g z + ∑ ξ ∈ m.support, m ξ * g (z - algebraMap Ω F ξ) + g u := by
  have h1 : ∀ ξ ∈ m.support, (z - algebraMap Ω F ξ) ^ m ξ ≠ 0 := fun ξ hξ => zpow_ne_zero _ (hm ξ hξ)
  have h2 : m.prod (fun ξ j => (z - algebraMap Ω F ξ) ^ j) ≠ 0 := Finset.prod_ne_zero_iff.2 h1
  have h3 := mul_ne_zero (zpow_ne_zero k hz) h2
  rw [Algebra.smul_def, h _ _ ((map_ne_zero _).2 he) (mul_ne_zero h3 hu), h _ _ h3 hu, h _ _ (zpow_ne_zero k hz) h2,
    h.map_pow_int hz, Finsupp.prod, h.finprod_2 _ _ h1, Finset.sum_congr rfl fun ξ hξ => h.map_pow_int (hm ξ hξ) (m ξ)]
  ring

theorem transfer {R : Type} [CommRing R] (M : reduction_problem_data Ω F S) (β : S.dependent_pair_type) (m : Ω →₀ ℤ) (o : valuation_subring_data_reduced_basis_valuation Ω F → ℤ)
    (g : valuation_subring_data_reduced_basis_valuation Ω F → R) (g' : Ω → R) (hm : ∀ ξ ∈ m.support, ∃! x, M.Over x β ∧ x.val (M.par β) = ξ)
    (ho : ∀ x, M.Over x β → o x = m (x.val (M.par β)))
    (hg : ∀ x, M.Over x β → o x ≠ 0 → g x = g' (x.val (M.par β))) :
    ∑ᶠ (x) (_ : M.Over x β), (o x : R) * g x = ∑ ξ ∈ m.support, (m ξ : R) * g' ξ := by
  choose pt existence_special_eigenvector huniq using hm
  rw [finsum_cond_eq_sum_of_cond_iff (fun x => (o x : R) * g x) (p := fun x => M.Over x β)
    (t := m.support.attach.image fun ξ => pt ξ.1 ξ.2), Finset.sum_image,
    ← Finset.sum_attach m.support]
  · refine Finset.sum_congr rfl fun ξ _ => ?_
    obtain ⟨h1, h2⟩ := existence_special_eigenvector ξ.1 ξ.2
    have h3 := ho _ h1
    rw [h2] at h3
    rw [hg _ h1 (h3 ▸ Finsupp.mem_support_iff.1 ξ.2), h2, h3]
  · intro ξ _ index_map_2 _ h
    exact Subtype.ext ((existence_special_eigenvector ξ.1 ξ.2).2.symm.trans ((congrArg (fun x => valuation_subring_data_reduced_basis_valuation.val x (M.par β)) h).trans
      (existence_special_eigenvector index_map_2.1 index_map_2.2).2))
  · intro x hx
    constructor
    · intro h
      have h0 : x.val (M.par β) ∈ m.support := by
        rw [Finsupp.mem_support_iff, ← ho x h]
        rintro h0
        simp [h0] at hx
      exact Finset.mem_image.2 ⟨⟨_, h0⟩, Finset.mem_attach _ _, (huniq _ h0 x ⟨h, rfl⟩).symm⟩
    · intro h
      obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 h
      exact (existence_special_eigenvector ξ.1 ξ.2).1

variable [alg_closed_char_zero_with_transcendental_ext Ω F] {t : Ω}

theorem local_form_existence (k : main_prop_structure) (ht : transcendental_extension_setup L t) (X : Frame Ω F) {b : ring_hom_data L t} {M : reduction_problem_data Ω F S} (hM : good_model b.1 M)
    (β : S.dependent_pair_type) {f : F} (hf : f ≠ 0) : ∃ (ε : ℝ) (j : ℤ) (m : Ω →₀ ℤ), (β ∉ S.count_in_N → j = 0) ∧
      (∀ ξ ∈ m.support, ∃! x, M.Over x β ∧ x.val (M.par β) = ξ) ∧
      (∀ x, M.Over x β → x.to_fin_conversion f = m (x.val (M.par β))) ∧ neg_log (M.v β.1 f) = ε ∧
      (M.lift_to_pair_construction Ω β f : ℝ) = j + ∑ ξ ∈ m.support, (m ξ : ℝ) ∧
      (β ∈ S.count_in_N → neg_log (M.v (S.H_dominates_image β).1 f) = ε + j * M.edge_length β + ∑ ξ ∈ m.support, m ξ * neg_log (b.1 ξ) ∧
        (M.lift_to_pair_construction Ω (S.H_dominates_image β) f : ℝ) = -j) ∧
      ∀ x, M.Over x β → x.to_fin_conversion f = 0 → neg_log (b.1 (x.val f)) =
        ε + j * neg_log (b.1 (x.val (M.par β))) + ∑ ξ ∈ m.support, m ξ * neg_log (b.1 (x.val (M.par β) - ξ)) := by
  have hC := k.def_X
  have hV := k.to_fiber_data ht hM
  obtain ⟨e, j, m, u, he, hj, hm, hu, rfl, ho⟩ := k.loc.factor L Ω F t ht X b S M hM β f hf
  obtain ⟨-, c2, matrix_divisibility_implies_subspace_preservation, -⟩ := k.loc.coord L Ω F t ht X b S M hM β
  obtain ⟨d1, d2, -⟩ := k.loc.clear L Ω F t ht X b S M hM β
  have hz : M.par β ≠ 0 := fun h => by simp [h] at matrix_divisibility_implies_subspace_preservation
  have hξ : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by
    have := (d1 ξ (hm ξ hξ)).1
    simp [h] at this
  have hu1 := hu.2 β (by simp)
  have group_action_jet_smoothness : is_logarithm_like fun a => (M.lift_to_pair_construction Ω β a : ℝ) := fun a a' ha ha' => by simp [hV.matrix_mul_2x2_entry β a a' ha ha']
  have s1 : ∀ a, M.v β.1 a = 1 → M.lift_to_pair_construction Ω β a = β.2.to_fin_conversion (M.red β.1 a) := fun a ha => by
    simpa using hV.eq_adjoined_ideal_of_homogeneous_agreement β a 1 (by simpa using ha)
  have e1 := transition_sum_vanishes group_action_jet_smoothness j m he hz hξ hu.map_ne_zero_2
  simp only [hV.has_valuation_shift_embedding β e he, s1 _ matrix_divisibility_implies_subspace_preservation, (hM.par β).2.1, s1 _ hu1.1,
    β.2.principal_congruent_one_implies_val_zero hC hu1.2] at e1
  rw [Finset.sum_congr rfl (g := fun ξ => (m ξ : ℝ)) fun ξ hξ => by
    rw [s1 _ (d1 ξ (hm ξ hξ)).1, (d1 ξ (hm ξ hξ)).2.1, (hM.par β).2.1]; simp] at e1
  refine ⟨neg_log (b.1 e), j, m, hj, fun ξ hξ => c2 ξ (hm ξ hξ), ho, ?_, by simpa using e1, fun hβ => ⟨?_, ?_⟩, ?_⟩
  · have := transition_sum_vanishes (compose_valuation_with_log (M.v β.1)) j m he hz hξ hu.map_ne_zero_2
    rw [Finset.sum_eq_zero fun ξ hξ => by rw [(d1 ξ (hm ξ hξ)).1, valuation_one_eq_zero_reduced_basis_valuation, mul_zero]] at this
    simpa [hM.ext, matrix_divisibility_implies_subspace_preservation, hu1.1, valuation_one_eq_zero_reduced_basis_valuation] using this
  · have := transition_sum_vanishes (compose_valuation_with_log (M.v (S.H_dominates_image β).1)) j m he hz hξ hu.map_ne_zero_2
    rw [Finset.sum_congr rfl (g := fun ξ => (m ξ : ℝ) * neg_log (b.1 ξ)) fun ξ hξ => by
      rw [(d1 ξ (hm ξ hξ)).2.2 hβ]] at this
    simpa [hM.ext, hu.one_relation_implies_val_one, valuation_one_eq_zero_reduced_basis_valuation, reduction_problem_data.edge_length] using this
  · have h1 := k.ratio_mod_p ht hM β hf
    have h2 := transfer (R := ℤ) M β m _ (fun _ => 1) (fun _ => 1) (fun ξ hξ => c2 ξ (hm ξ hξ)) ho fun _ _ _ => rfl
    simp only [Int.cast_id, mul_one] at h2
    rw [h2, if_pos hβ] at h1
    have h3 := congrArg (Int.cast : ℤ → ℝ) h1
    push_cast at h3 e1
    linarith
  · intro x hx h0
    have hp : x.upper_tail_sup 0 (M.par β) := (hM.par β).1.1 x hx
    rw [← lead_at_zero_exponent b.1 h0, transition_sum_vanishes (lead_is_additive_valuation hC b.1 x) j m he hz hξ hu.map_ne_zero_2,
      lead_at_zero_exponent b.1 (hC.trivial_on_base Ω F x e he), x.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx,
      lead_at_zero_exponent b.1 (hu.1 x hx).1, valuation_one_near_one.valuation_one_near_one_implies_val_one b.1 (hu.1 x hx).2, valuation_one_eq_zero_reduced_basis_valuation, add_zero]
    congr 1
    · congr 1
      by_cases hβ : β ∈ S.count_in_N
      · rw [lead_at_zero_exponent b.1 (d2 hβ x hx)]
      · simp [hj hβ]
    · refine Finset.sum_congr rfl fun ξ h => ?_
      have frame_derivative_formula : x.val (M.par β - algebraMap Ω F ξ) = x.val (M.par β) - ξ := by
        rw [x.val_subtraction hC hp (x.zero_algebraMap hC.trivial_on_base ξ), x.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]
      have kernel_nonzero : x.val (M.par β) - ξ ≠ 0 := fun h' => Finsupp.mem_support_iff.1 h (by
        rw [← sub_eq_zero.1 h', ← ho x hx, h0])
      rw [lead_at_zero_exponent b.1 ((x.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC (hξ ξ h)
        (x.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hp (x.zero_algebraMap hC.trivial_on_base ξ))).1 (frame_derivative_formula ▸ kernel_nonzero)), frame_derivative_formula]

end branch_data

theorem inter_namespace_implication_f : inter_implication_f := by
  intro k L Ω F _ _ _ _ _ _ t ht X b S M hM β f f' hf hf' hd
  obtain ⟨ε, j, m, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7⟩ := branch_data.local_form_existence k ht X hM β hf
  obtain ⟨ε', j', m', exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold, poly_struct_invariance, p_adic_quotient_comp⟩ := branch_data.local_form_existence k ht X hM β hf'
  have hs : ∑ ξ ∈ m.support, (m ξ : ℝ) * ∑ index_map_2 ∈ m'.support, m' index_map_2 * neg_log (b.1 (ξ - index_map_2)) =
      ∑ index_map_2 ∈ m'.support, (m' index_map_2 : ℝ) * ∑ ξ ∈ m.support, m ξ * neg_log (b.1 (index_map_2 - ξ)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun index_map_2 _ => Finset.sum_congr rfl fun ξ _ => ?_
    rw [b.1.map_sub_swap]
    ring
  unfold bilinear_valuation_defect
  rw [branch_data.transfer M β m _ _ (fun ξ => ε' + j' * neg_log (b.1 ξ) + ∑ index_map_2 ∈ m'.support, m' index_map_2 * neg_log (b.1 (ξ - index_map_2))) a2 a3
      fun x hx h => p_adic_quotient_comp x hx ((hd x hx).resolve_left h),
    branch_data.transfer M β m' _ _ (fun ξ => ε + j * neg_log (b.1 ξ) + ∑ index_map_2 ∈ m.support, m index_map_2 * neg_log (b.1 (ξ - index_map_2))) product_le_exponential card_le_two_pow_threshold
      fun x hx h => a7 x hx ((hd x hx).resolve_right h), a_le_t_minus_invR_times_J_with_Q, complex_expression_le_bound, ackermann_bound_by_A, bound_le_two_pow_threshold]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_left_comm _ (j : ℝ), mul_left_comm _ (j' : ℝ),
    ← Finset.mul_sum, hs]
  by_cases hβ : β ∈ S.count_in_N
  · rw [if_pos hβ, if_pos hβ, (iterate_ack_four_le_ack_six hβ).1, (iterate_ack_four_le_ack_six hβ).2, (poly_struct_invariance hβ).1, (poly_struct_invariance hβ).2]
    ring
  · rw [if_neg hβ, if_neg hβ, a1 hβ, exponential_size_bound hβ]
    push_cast
    ring

end bounded_height_framework.scheme_height_bounds.Inter
