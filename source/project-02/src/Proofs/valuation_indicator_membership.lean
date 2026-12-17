import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_indicator_nonnegativity

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem module_map_invariance {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) {β : S.dependent_pair_type} {x : F} (h : x ∈ M.computable_with_exp_bound β) :
    x ∈ M.computable_with_exp_bound (S.H_dominates_image β) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y hy => h1 y ?_, h3, by rw [S.involution_is_identity]; exact h2⟩
  unfold reduction_problem_data.Over at hy ⊢
  rw [S.involution_is_identity] at hy
  exact hy.symm

theorem neighbor_preserves_edge_set {S : galois_frame_structure L} {β : S.dependent_pair_type} (h : β ∈ S.count_in_N) : S.H_dominates_image β ∈ S.count_in_N := by
  unfold galois_frame_structure.count_in_N at h ⊢
  rw [Set.Finite.mem_toFinset] at h ⊢
  intro h'
  rw [S.involution_is_identity] at h'
  exact h h'.symm

theorem valuation_indicator_formula {S : galois_frame_structure L} (i : S.ι) (P : valuation_subring_data_reduced_basis_valuation L (S.K i)) :
    S.indicator_divisor i P = if (⟨i, P⟩ : S.dependent_pair_type) ∈ S.count_in_N then 1 else 0 := by
  unfold galois_frame_structure.indicator_divisor
  apply divisor_data.finite_support_sum_eval
  refine (Set.Finite.preimage (f := Sigma.mk i) (fun _ _ _ _ h => sigma_mk_injective h)
    S.count_in_N.finite_toSet).subset ?_
  intro P hP
  by_contra h
  apply hP
  show (if (⟨i, P⟩ : S.dependent_pair_type) ∈ S.count_in_N then (1 : ℤ) else 0) = 0
  rw [ite_eq_right_iff]
  exact fun h' => absurd h' h

theorem weight_nonneg_dual_basis_indicator_properties {S : galois_frame_structure L} (i : S.ι) (P : valuation_subring_data_reduced_basis_valuation L (S.K i)) : 0 ≤ S.indicator_divisor i P := by
  rw [valuation_indicator_formula]
  split_ifs <;> norm_num

theorem derivation_nonneg {K : Type} [Field K] [Algebra L K] {D : divisor_data L K} (hD : 0 ≤ D) :
    0 ≤ D.degree_2 := by
  unfold divisor_data.degree_2 Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using hD P

end valuation_indicator_nonnegativity

theorem valuation_indicator_nonnegativity : lattice_axioms_to_linear_independence_vanishing := by
  intro k hR wronskian_valuation_bounds h_cast_nonneg_2 hO L Ω F _ _ _ _ _ _ t ht X b S M hM G n a hG hn ha
  have cl := k.def_X
  have h_tail_span := cl.valuation_log_index_multiplicative_height_valuation_decompositio
  have mult_to_add_valuation := cl.multiplicative_to_additive_valuation
  have a1_2 := k.to_fiber_data ht hM
  obtain ⟨-, hRb⟩ := hR L Ω F t ht X b S M hM
  have g1 := wronskian_valuation_bounds L Ω F t ht X b S M hM G hG
  have surjective_cover := hO L Ω F t ht X b S M hM
  have reg : ∀ β, ∀ x ∈ M.computable_with_exp_bound β, M.v β.1 x ≤ 1 ∧ β.2.upper_tail_sup 0 (M.red β.1 x) := fun β x hx =>
    ((hRb β).1 x).1 ((hRb β).2.2.2 x hx).1
  have hsub : ∀ i x y, M.v i x ≤ 1 → M.v i y ≤ 1 → M.v i (x - y) ≤ 1 := fun i x y hx hy =>
    ((M.v i).map_sub x y).trans (max_le hx hy)
  have hc : ∀ i, ∃ c : Ω, ∀ P, M.v i (c • G ⟨i, P⟩) = 1 := by
    intro i
    have := cl.infinitely_many_valuations_2 L (S.K i)
    obtain ⟨P0⟩ : Nonempty (valuation_subring_data_reduced_basis_valuation L (S.K i)) := inferInstance
    obtain ⟨c, hc⟩ := a1_2.scale i (G ⟨i, P0⟩) (hG.ne _)
    refine ⟨c, fun P => ?_⟩
    rw [a1_2.smul] at hc ⊢
    rwa [hG.size i P P0]
  choose c hc using hc
  have h_conjugation_transfer : ∀ β : S.dependent_pair_type, M.v β.1 (c β.1 • G β) = 1 := fun β => hc β.1 β.2
  have hc0 : ∀ β : S.dependent_pair_type, algebraMap Ω F (c β.1) ≠ 0 := fun β h0 => by
    have := h_conjugation_transfer β
    rw [Algebra.smul_def, h0, zero_mul, map_zero] at this
    exact zero_ne_one this
  have hW : ∀ β : S.dependent_pair_type, M.red β.1 (c β.1 • G β) ≠ 0 := fun β h0 => by
    have := ((hM.extend_valuation_zero β.1 _ (h_conjugation_transfer β).le).mp h0)
    rw [h_conjugation_transfer β] at this
    exact lt_irrefl _ this
  have h_val_lt_one_12 : ∀ β : S.dependent_pair_type, gauss_valuation_on_field_extension M G β.1 β.2 = -β.2.to_fin_conversion (M.red β.1 (c β.1 • G β)) := fun β => by
    rw [(g1.2.1 β).1, a1_2.eq_adjoined_ideal_of_homogeneous_agreement β (G β) (c β.1) (h_conjugation_transfer β)]
  have h_surj_5 : ∀ β : S.dependent_pair_type, β.2.upper_tail_sup (-β.2.to_fin_conversion (M.red β.1 (c β.1 • G β)))
      (M.red β.1 (c β.1 • G β))⁻¹ := fun β =>
    (β.2.iff_le_valuation (inv_ne_zero (hW β))).mpr (by rw [β.2.valuation_inv_negates h_tail_span (hW β)])
  have hca : ∀ β : S.dependent_pair_type, c β.1 • a β = (a β / G β) * (c β.1 • G β) := fun β => by
    rw [Algebra.smul_def, Algebra.smul_def]
    field_simp [hG.ne β]
  have h_exists_poly : ∀ β : S.dependent_pair_type, M.v β.1 (c β.1 • a β) ≤ 1 := fun β => by
    rw [hca, map_mul, h_conjugation_transfer, mul_one]
    exact (reg β _ (ha β).1).1
  have hA : ∀ β : S.dependent_pair_type, β.2.upper_tail_sup (β.2.to_fin_conversion (M.red β.1 (c β.1 • G β))) (M.red β.1 (c β.1 • a β)) :=
    fun β => by
      rw [hca, hM.cast_zmod_mul _ _ _ (reg β _ (ha β).1).1 (h_conjugation_transfer β).le]
      simpa using β.2.field_valuation_mul h_tail_span (reg β _ (ha β).1).2 ((β.2.iff_le_valuation (hW β)).mpr le_rfl)
  have hf : ∀ i, ∃ f : S.K i, ∀ P : valuation_subring_data_reduced_basis_valuation L (S.K i),
      P.upper_tail_sup (n i P + S.indicator_divisor i P - gauss_valuation_on_field_extension M G i P) (f - M.red i (c i • a ⟨i, P⟩)) := by
    intro i
    set E : divisor_data L (S.K i) := gauss_valuation_on_field_extension M G i - n i - S.indicator_divisor i with hE
    have hbot : bounded_element_submodule L ((1 : ℤ) • (S.X i).K + -E) = ⊥ := by
      apply cl.neg_degree_trivial
      rw [divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, divisor_data.valuation_neg_reduced_basis_valuation, hE, divisor_data.degree_sub,
        divisor_data.degree_sub]
      have h1 : S.d i + (n i).degree_2 < (gauss_valuation_on_field_extension M G i).degree_2 := (hn i).2
      have h2 : S.d i = ((S.X i).K + S.indicator_divisor i).degree_2 := rfl
      rw [divisor_data.add_is_additive] at h2
      omega
    obtain ⟨f, hf1, hf2⟩ := (cl.dual_height_monotonicity_statement L (S.K i) (S.X i) E ((n i).support ∪ (S.indicator_divisor i).support)
      fun P => M.red i (c i • a ⟨i, P⟩)).mpr (by
        intro q hq
        have zero_character_bounded_denominator : q = 0 := by
          have h' : q ∈ bounded_element_submodule L ((1 : ℤ) • (S.X i).K + -E) := hq
          rw [hbot] at h'
          exact (Submodule.mem_bot L).mp h'
        subst zero_character_bounded_denominator
        apply Finset.sum_eq_zero
        intro P _
        have h3 := (cl.h_frame_map_linearity L (S.K i) (S.X i) P 0 0 0).1
        simp only [mul_zero, add_zero] at h3 ⊢
        linear_combination -h3)
    refine ⟨f, fun P => ?_⟩
    have h_conjugation : -(E P) = n i P + S.indicator_divisor i P - gauss_valuation_on_field_extension M G i P := by
      rw [hE]
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      ring
    by_cases hP : P ∈ (n i).support ∪ (S.indicator_divisor i).support
    · rw [← h_conjugation]
      exact hf1 P hP
    · have quadratic_form_real_part_nonnegativity : n i P = 0 := by
        by_contra h0
        exact hP (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h0))
      have h_c0_ne_zero : S.indicator_divisor i P = 0 := by
        by_contra h0
        exact hP (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h0))
      rw [← h_conjugation]
      apply P.val_sub_valuation_algebraic_properties_3 h_tail_span mult_to_add_valuation (hf2 P hP)
      rw [h_conjugation, quadratic_form_real_part_nonnegativity, h_c0_ne_zero, zero_add, zero_sub, h_val_lt_one_12 ⟨i, P⟩, neg_neg]
      exact hA ⟨i, P⟩
  choose f hf using hf
  have hlift : ∀ i, ∃ y : F, M.v i y ≤ 1 ∧ M.red i y = f i := fun i => hM.reduced_surjective i (f i)
  choose y hyv hyr using hlift
  set h : S.ι → F := fun i => (c i)⁻¹ • y i with hh
  have gauss_valuation_on_polynomials : ∀ β : S.dependent_pair_type, ∀ x, M.v β.1 x ≤ 1 → M.v β.1 (x / (c β.1 • G β)) ≤ 1 ∧
      M.red β.1 (x / (c β.1 • G β)) = M.red β.1 x * (M.red β.1 (c β.1 • G β))⁻¹ := by
    intro β x hx
    have hi : M.v β.1 (c β.1 • G β)⁻¹ = 1 := by rw [map_inv₀, h_conjugation_transfer, inv_one]
    refine ⟨by rw [map_div₀, h_conjugation_transfer, div_one]; exact hx, ?_⟩
    rw [div_eq_mul_inv, hM.cast_zmod_mul _ _ _ hx hi.le, a1_2.inv _ _ (h_conjugation_transfer β)]
  have h_maps_to_set : ∀ β : S.dependent_pair_type, h β.1 / G β = y β.1 / (c β.1 • G β) := fun β => by
    simp only [hh, Algebra.smul_def, map_inv₀]
    have := hc0 β
    field_simp [hG.ne β]
  have h_ratio_eq : ∀ β : S.dependent_pair_type, (h β.1 - a β) / G β = (y β.1 - c β.1 • a β) / (c β.1 • G β) :=
    fun β => by
      simp only [hh, Algebra.smul_def, map_inv₀]
      have := hc0 β
      field_simp [hG.ne β]
  have h_tensor_table_evaluate : ∀ β : S.dependent_pair_type, M.v β.1 (h β.1 / G β) ≤ 1 := fun β => by
    rw [h_maps_to_set]
    exact (gauss_valuation_on_polynomials β _ (hyv β.1)).1
  have h_m_v_bound : ∀ β : S.dependent_pair_type, M.v β.1 ((h β.1 - a β) / G β) ≤ 1 := fun β => by
    rw [sub_div]
    exact hsub _ _ _ (h_tensor_table_evaluate β) (reg β _ (ha β).1).1
  have key : ∀ β : S.dependent_pair_type, β.2.upper_tail_sup (n β.1 β.2 + S.indicator_divisor β.1 β.2)
      (M.red β.1 ((h β.1 - a β) / G β)) := fun β => by
    have frame_derivative_formula := hsub _ _ _ (hyv β.1) (h_exists_poly β)
    rw [h_ratio_eq, (gauss_valuation_on_polynomials β _ frame_derivative_formula).2, a1_2.sub _ _ _ (hyv β.1) (h_exists_poly β), hyr]
    refine β.2.val_mono_valuation_algebraic_properties_3 (le_of_eq ?_) (β.2.field_valuation_mul h_tail_span (hf β.1 β.2) (h_surj_5 β))
    rw [h_val_lt_one_12 β]
    ring
  have ev_injective_second : ∀ (γ : S.dependent_pair_type) (x z : F), M.v γ.1 x ≤ 1 → M.v γ.1 z ≤ 1 → γ.2.upper_tail_sup 0 (M.red γ.1 z) →
      γ.2.upper_tail_sup 1 (M.red γ.1 (x - z)) → γ.2.upper_tail_sup 0 (M.red γ.1 x) ∧ M.ev γ x = M.ev γ z := by
    intro γ x z hx hz norm_nonneg_z h1
    have hr : M.red γ.1 x = M.red γ.1 (x - z) + M.red γ.1 z := by
      rw [← hM.cast_zmod_add _ _ _ (hsub _ _ _ hx hz) hz, sub_add_cancel]
    refine ⟨by rw [hr]; exact mult_to_add_valuation _ _ γ.2 0 _ _ (γ.2.val_mono_valuation_algebraic_properties_3 (by norm_num) h1) norm_nonneg_z, ?_⟩
    show γ.2.val (M.red γ.1 x) = γ.2.val (M.red γ.1 z)
    apply γ.2.val_one_eq h_tail_span mult_to_add_valuation cl.trivial_on_base cl.val_residue_approx
    rw [hr, add_sub_assoc]
    exact mult_to_add_valuation _ _ γ.2 1 _ _ h1 (γ.2.val_residue_exists cl.val_residue_approx norm_nonneg_z)
  have exists_semi_regular_element : ∀ (γ : S.dependent_pair_type) (x z : F), M.v γ.1 x ≤ 1 → M.v γ.1 z ≤ 1 →
      γ.2.upper_tail_sup 0 (M.red γ.1 z) → γ.2.upper_tail_sup 0 (M.red γ.1 (x - z)) → γ.2.upper_tail_sup 0 (M.red γ.1 x) := by
    intro γ x z hx hz norm_nonneg_z h0
    rw [← sub_add_cancel x z, hM.cast_zmod_add _ _ _ (hsub _ _ _ hx hz) hz]
    exact mult_to_add_valuation _ _ γ.2 0 _ _ h0 norm_nonneg_z
  have commutator_in_r : ∀ β : S.dependent_pair_type, h β.1 / G β ∈ valuation_subring_from_beta M β := fun β => by
    rw [(hRb β).1]
    have hz := reg β _ (ha β).1
    refine ⟨h_tensor_table_evaluate β, exists_semi_regular_element β _ _ (h_tensor_table_evaluate β) hz.1 hz.2 ?_⟩
    rw [← sub_div]
    refine β.2.val_mono_valuation_algebraic_properties_3 ?_ (key β)
    have := (hn β.1).1 β.2
    have := valuation_indicator_nonnegativity.weight_nonneg_dual_basis_indicator_properties β.1 β.2
    simp only [Finsupp.coe_zero, Pi.zero_apply] at *
    omega
  have hnn : ∀ γ : S.dependent_pair_type, γ ∈ S.count_in_N → 1 ≤ n γ.1 γ.2 + S.indicator_divisor γ.1 γ.2 := fun γ hγ => by
    have hc1 : S.indicator_divisor γ.1 γ.2 = 1 := by
      rw [valuation_indicator_nonnegativity.valuation_indicator_formula]
      split_ifs with h'
      · rfl
      · exact absurd hγ h'
    have := (hn γ.1).1 γ.2
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    omega
  have extended_node_to_base : ∀ β ∈ S.count_in_N, M.ev β (h β.1 / G β) = M.ev (S.H_dominates_image β) (h (S.H_dominates_image β).1 / G β) := by
    intro β hβ
    have hz := reg β _ (ha β).1
    have e1 := (ev_injective_second β _ _ (h_tensor_table_evaluate β) hz.1 hz.2 (by
      rw [← sub_div]; exact β.2.val_mono_valuation_algebraic_properties_3 (hnn β hβ) (key β))).2
    have hγ : S.H_dominates_image β ∈ S.count_in_N := valuation_indicator_nonnegativity.neighbor_preserves_edge_set hβ
    have reg_apply := reg (S.H_dominates_image β) _ (valuation_indicator_nonnegativity.module_map_invariance M (ha β).1)
    have reg_invariance := reg (S.H_dominates_image β) _ (valuation_indicator_nonnegativity.module_map_invariance M (hG.H_dominates_image β))
    have dist_triangle_ineq : a (S.H_dominates_image β) = a β := (ha β).2
    have h_ratio_rewrite : h (S.H_dominates_image β).1 / G β = (h (S.H_dominates_image β).1 / G (S.H_dominates_image β)) * (G (S.H_dominates_image β) / G β) := by
      field_simp [hG.ne β, hG.ne (S.H_dominates_image β)]
    have h_bound_117 : h (S.H_dominates_image β).1 / G β - a β / G β =
        ((h (S.H_dominates_image β).1 - a (S.H_dominates_image β)) / G (S.H_dominates_image β)) * (G (S.H_dominates_image β) / G β) := by
      rw [dist_triangle_ineq]
      field_simp [hG.ne β, hG.ne (S.H_dominates_image β)]
    have hx' : M.v (S.H_dominates_image β).1 (h (S.H_dominates_image β).1 / G β) ≤ 1 := by
      rw [h_ratio_rewrite, map_mul]
      exact mul_le_one' (h_tensor_table_evaluate _) reg_invariance.1
    have e2 := (ev_injective_second (S.H_dominates_image β) _ _ hx' reg_apply.1 reg_apply.2 (by
      rw [h_bound_117, hM.cast_zmod_mul _ _ _ (h_m_v_bound _) reg_invariance.1]
      refine (S.H_dominates_image β).2.val_mono_valuation_algebraic_properties_3 ?_ ((S.H_dominates_image β).2.field_valuation_mul h_tail_span (key _) reg_invariance.2)
      have := hnn _ hγ
      omega)).2
    have eval_one_neg_three_sum_twelve := ((hRb β).2.2.2 _ (ha β).1).2.1
    rw [e1, e2, eval_one_neg_three_sum_twelve]
  have h_intro_vars : tree_data_validity M G (∅ : Set S.ι) := by
    refine ⟨fun β _ h0 => by simp at h0, fun i h0 => by simp at h0, fun i _ => ?_⟩
    have := valuation_indicator_nonnegativity.derivation_nonneg (hn i).1
    have h1 := (hn i).2
    omega
  obtain ⟨-, hon⟩ := surjective_cover G ∅ hG h_intro_vars
  obtain ⟨φ, hφ, h_phi_eq_sum⟩ := hon h commutator_in_r extended_node_to_base
  refine ⟨φ, hφ, fun β => ?_⟩
  have log_height_upper_bound_height_bounds_and_monotonicity : gauss_valuation_supremum M G β.1 = M.v β.1 (G β) := (g1.2.1 β).2.2.1
  have h_min_spec : 0 < M.v β.1 (G β) := by
    rw [pos_iff_ne_zero]
    exact (M.v β.1).ne_zero_iff.mpr (hG.ne β)
  have hlt : M.v β.1 ((φ - h β.1) / G β) < 1 := by
    rw [map_div₀, div_lt_one h_min_spec, ← log_height_upper_bound_height_bounds_and_monotonicity]
    exact h_phi_eq_sum β.1
  have hsplit : (φ - a β) / G β = (φ - h β.1) / G β + (h β.1 - a β) / G β := by ring
  rw [hsplit, hM.cast_zmod_add _ _ _ hlt.le (h_m_v_bound β), (hM.extend_valuation_zero _ _ hlt.le).mpr hlt, zero_add]
  exact key β

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
