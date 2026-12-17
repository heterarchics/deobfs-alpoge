import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2
import Proofs.valuation_bound_linear_map

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions partial_fraction_valuation
open scoped NNReal Classical Matrix

theorem extended_scheme_to_galois_injectivity_chain : main_implication_7_extended_scheme_cofinal_bounds := by
  intro k valuation_extension_property_via_adjoin h_intro_112 h_intro_33 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA
  set X := E.X with hX
  have hC := k.def_X
  have hM : full_reduction_structure_axioms X b.1 M := hP.model
  have hpre := hM.pre
  have hF : correlation_vanishing_condition X b.1 M := good_model_construction k hB X b M hM
  have hsub : P ⊆ S.count_in_N := hP.sub
  have := hB.char
  have hb2 : b.1 2 = 1 := by
    have h := b.b_algebraMap_ne_zero (a := (2 : L)) two_ne_zero
    rwa [map_ofNat] at h
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ y, X.residue_map_abbrev y 0 = 0 := fun y => by simpa using (hC.h_frame_map_linearity Ω F X y 0 0 0).2
  have := hC.infinitely_many_valuations_2 Ω F
  choose! Y Y' h_second_7 y_in_orbit chosen_property h_base_change_eq choose_witness h_choose_result using
    fun β (hβ : β ∈ P) => h_intro_112 L Ω F t hB X b S M hpre β (hsub hβ) _ (hA.width β hβ)
  obtain ⟨D, h_clearable_product, hinj, hD⟩ := h_intro_33 L Ω F t hB hg X b S M hM
  have hx0 : X.x ≠ 0 := fun h => by
    have := X.hD
    rw [h, map_zero] at this
    exact zero_ne_one this
  set number_field_bounds_and_valuation_estimates := (hC.valuation_finite_support_3 Ω F X.x hx0).toFinset with filtered_set_2
  have h_shifted_eval : ∀ y j, y ∉ number_field_bounds_and_valuation_estimates → E.place_product_bound y.R j = 0 := by
    intro y j hy
    have h0 : y.to_fin_conversion X.x = 0 := by simpa [number_field_bounds_and_valuation_estimates] using hy
    have hmem : X.x ∈ y.R := (hC.valuation_ring_char Ω F y X.x).2 (Or.inr h0.ge)
    exact ite_eq_left hmem
  set param_ineq := P.biUnion fun β => ({Y β, Y' β} : Finset (valuation_subring_data_reduced_basis_valuation Ω F)) with h_witness_89
  have h_mem_iff_exists : ∀ y, y ∈ param_ineq ↔ ∃ β ∈ P, y = Y β ∨ y = Y' β := by
    intro y
    simp [param_ineq]
  have h_disjoint_from_y : ∀ y, y ∉ param_ineq → ∀ β ∈ P, y ≠ Y β ∧ y ≠ Y' β := fun y hy β hβ =>
    ⟨fun e => hy ((h_mem_iff_exists y).2 ⟨β, hβ, Or.inl e⟩), fun e => hy ((h_mem_iff_exists y).2 ⟨β, hβ, Or.inr e⟩)⟩
  have norm_inv_two_rat_le_one : ∀ q ∈ X.R 2 0, ∀ y : valuation_subring_data_reduced_basis_valuation Ω F, y.upper_tail_sup (-(2 * X.K y)) q := by
    intro q hq y
    have := (hC.valuation_ring_membership Ω F _ q).1 hq y
    simpa [Frame.R] using this
  have hw0 : ∀ k, w k ≠ 0 := fun k h => by
    have h1 := hA.on.apply k
    simp only [h, inv_zero, zero_smul] at h1
    rw [hA.on.witt_map_zero] at h1
    exact zero_ne_one h1
  let ψ : Fin ρ → F →ₗ[Ω] Ω := fun j => ∑ y ∈ number_field_bounds_and_valuation_estimates, linear_map_mul_eval X hC y (E.place_product_bound y.R j) -
    ∑ β ∈ P, if j = io β then linear_map_mul_eval X hC (Y β) (partial_fraction_simple_pole X M β) + linear_map_mul_eval X hC (Y' β) (partial_fraction_simple_pole X M β) else 0
  have hψ : ∀ j q, ψ j q = ∑ y ∈ number_field_bounds_and_valuation_estimates, X.residue_map_abbrev y (E.place_product_bound y.R j * q) - ∑ β ∈ P,
      if j = io β then X.residue_map_abbrev (Y β) (partial_fraction_simple_pole X M β * q) + X.residue_map_abbrev (Y' β) (partial_fraction_simple_pole X M β * q) else 0 := by
    intro j q
    simp only [ψ, LinearMap.sub_apply, LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs <;> simp [linear_map_mul_eval_apply]
  have h_matrix_identity_2 : ∀ j k, ∑ y ∈ number_field_bounds_and_valuation_estimates, X.residue_map_abbrev y (E.place_product_bound y.R j * η k) = if j = k then 1 else 0 := by
    intro j k
    rw [← hE.dual j k, finsum_eq_sum_of_support_subset _ (s := number_field_bounds_and_valuation_estimates) ?_]
    intro y hy
    by_contra h
    exact (Function.mem_support.1 hy) (by rw [h_shifted_eval y j h, zero_mul, house_zero_eq_zero_house_function_and_theta_polynomials])
  have hbound : ∀ j k, b.1 (ψ j (η k)) ≤ b.1 (w k) := by
    intro j k
    rw [hψ, h_matrix_identity_2]
    by_cases hj : ∃ β ∈ P, io β = j
    · obtain ⟨β, hβ, rfl⟩ := hj
      have hsum : (∑ β' ∈ P, if io β = io β' then X.residue_map_abbrev (Y β') (partial_fraction_simple_pole X M β' * η k) +
          X.residue_map_abbrev (Y' β') (partial_fraction_simple_pole X M β' * η k) else 0) =
          X.residue_map_abbrev (Y β) (partial_fraction_simple_pole X M β * η k) + X.residue_map_abbrev (Y' β) (partial_fraction_simple_pole X M β * η k) := by
        rw [Finset.sum_eq_single_of_mem β hβ]
        · exact ite_eq_left rfl
        · intro β' hβ' kernel_nonzero
          exact ite_eq_right fun e => kernel_nonzero (hA.inj hβ' hβ e.symm)
      rw [hsum]
      refine length_bound_via_parameters X M hC hF hb2 (hsub hβ) (hw0 _) (y_in_orbit β hβ) (chosen_property β hβ) (h_choose_result β hβ)
        (fun a ha h => (choose_witness β hβ a ha).1 h) (hw0 k) ?_ ?_
      · by_cases hk : io β = k
        · exact Or.inr ⟨by rw [hk], ite_eq_left hk⟩
        · exact Or.inl (ite_eq_right hk)
      · obtain ⟨a, ha, a', ha', he⟩ := hA.value β hβ k
        refine ⟨a, ha, a', ha', ?_⟩
        rw [← he]
        congr 1
        by_cases hk : io β = k
        · simp [hk]
        · simp [hk, Ne.symm hk]
    · simp only [not_exists, not_and] at hj
      have hsum : (∑ β ∈ P, if j = io β then X.residue_map_abbrev (Y β) (partial_fraction_simple_pole X M β * η k) +
          X.residue_map_abbrev (Y' β) (partial_fraction_simple_pole X M β * η k) else 0) = 0 :=
        Finset.sum_eq_zero fun β hβ => ite_eq_right fun e => hj β hβ e.symm
      rw [hsum, sub_zero]
      by_cases hk : j = k
      · subst hk
        rw [ite_eq_left rfl, hA.one j hj]
      · rw [ite_eq_right hk, map_zero]
        exact zero_le
  have h_sum_bound_3 : ∀ j (q : X.R 2 0), b.1 ((ψ j).domRestrict (X.R 2 0) q) ≤ frame_sup_norm_reduced_basis_valuation X 2 b.1 q.1 := fun j q => by
    rw [LinearMap.domRestrict_apply]
    exact valuation_bound_on_span_partial_fraction_valuation b.1 _ hA.on (ψ j) (hbound j) (by rw [hE.span]; exact q.2)
  choose cs h_xs_zero hcs using fun j => hD ((ψ j).domRestrict (X.R 2 0)) (h_sum_bound_3 j)
  have h_lift_sub : ∀ y (f g : F), X.residue_map_abbrev y (f - g) = X.residue_map_abbrev y f - X.residue_map_abbrev y g := by
    intro y f g
    have e : f - g = f + algebraMap Ω F (-1) * g := by simp [sub_eq_add_neg]
    rw [e, (hC.h_frame_map_linearity Ω F X y _ _ 0).1, (hC.h_frame_map_linearity Ω F X y _ 0 (-1)).2]
    ring
  have hdisj : (P : Set S.dependent_pair_type).PairwiseDisjoint fun β => ({Y β, Y' β} : Finset (valuation_subring_data_reduced_basis_valuation Ω F)) := by
    intro β hβ β' hβ' kernel_nonzero
    refine Finset.disjoint_left.2 fun y hy hy' => ?_
    have ho : M.Over y β := by
      rcases Finset.mem_insert.1 hy with e | e
      · exact e ▸ y_in_orbit β hβ
      · exact (Finset.mem_singleton.1 e) ▸ chosen_property β hβ
    have ho' : M.Over y β' := by
      rcases Finset.mem_insert.1 hy' with e | e
      · exact e ▸ y_in_orbit β' hβ'
      · exact (Finset.mem_singleton.1 e) ▸ chosen_property β' hβ'
    rcases M.over_number_unique ho ho' with e | e
    · exact kernel_nonzero e.symm
    · exact hA.edge β hβ (e ▸ hβ')
  have image_in_finite_set : ∀ y ∈ param_ineq, M.sp y ∈ S.count_in_N := by
    intro y hy
    obtain ⟨β, hβ, e⟩ := (h_mem_iff_exists y).1 hy
    have ho : M.Over y β := by
      rcases e with e | e
      · exact e ▸ y_in_orbit β hβ
      · exact e ▸ chosen_property β hβ
    rcases ho with e | e
    · exact e ▸ hsub hβ
    · exact e ▸ S.action_membership_equiv.2 (hsub hβ)
  have disjoint_d : Disjoint param_ineq D := Finset.disjoint_left.2 fun y hy h_approx_growth => h_clearable_product y h_approx_growth (image_in_finite_set y hy)
  set box_kernel_intersection := number_field_bounds_and_valuation_estimates ∪ param_ineq ∪ D with main_implication_20
  have q_in_relation : ∀ j, ∀ q ∈ X.R 2 0,
      ∑ y ∈ box_kernel_intersection, X.residue_map_abbrev y ((E.place_product_bound y.R j - def_witt_product_neg_z X M P io D cs (M.sp y) j) * q) = 0 := by
    intro j q hq
    have h_eq_q := norm_inv_two_rat_le_one q hq
    simp only [sub_mul, h_lift_sub, Finset.sum_sub_distrib]
    have h1 : ∑ y ∈ box_kernel_intersection, X.residue_map_abbrev y (E.place_product_bound y.R j * q) = ∑ y ∈ number_field_bounds_and_valuation_estimates, X.residue_map_abbrev y (E.place_product_bound y.R j * q) := by
      refine (Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm
      · simp [box_kernel_intersection, hy]
      · rw [h_shifted_eval y j hy, zero_mul, house_zero_eq_zero_house_function_and_theta_polynomials]
    have h2 : ∑ y ∈ box_kernel_intersection, X.residue_map_abbrev y (def_witt_product_neg_z X M P io D cs (M.sp y) j * q) =
        ∑ y ∈ param_ineq ∪ D, X.residue_map_abbrev y (def_witt_product_neg_z X M P io D cs (M.sp y) j * q) := by
      refine (Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm
      · rcases Finset.mem_union.1 hy with h | h <;> simp [box_kernel_intersection, h]
      · have h_19 : y ∉ param_ineq := fun h => hy (Finset.mem_union_left _ h)
        have h_approx_growth : y ∉ D := fun h => hy (Finset.mem_union_right _ h)
        exact hC.frame_vanishing_2 Ω F X y _ (y.val_mono_valuation_algebraic_properties_3 (le_of_eq (by ring)) (y.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio
          (valuation_of_partial_fraction_at_nonbranch X M hC hF hsub cs h_base_change_eq y (h_disjoint_from_y y h_19) h_approx_growth j) (h_eq_q y)))
    have h3 : ∑ y ∈ D, X.residue_map_abbrev y (def_witt_product_neg_z X M P io D cs (M.sp y) j * q) = ψ j q := by
      have := hcs j ⟨q, hq⟩
      rw [LinearMap.domRestrict_apply] at this
      rw [this]
      exact Finset.sum_congr rfl fun y hy => partial_fraction_valuation_identity X M hC hF hsub h_clearable_product hinj cs hy j (h_eq_q y)
    have h4 : ∑ y ∈ param_ineq, X.residue_map_abbrev y (def_witt_product_neg_z X M P io D cs (M.sp y) j * q) = ∑ β ∈ P,
        if j = io β then X.residue_map_abbrev (Y β) (partial_fraction_simple_pole X M β * q) + X.residue_map_abbrev (Y' β) (partial_fraction_simple_pole X M β * q) else 0 := by
      rw [h_witness_89, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [Finset.sum_pair (h_second_7 β hβ), partial_fraction_at_branch_point X M hC hF hsub hA.H_dominates_image h_clearable_product cs hβ (y_in_orbit β hβ) j (h_eq_q _),
        partial_fraction_at_branch_point X M hC hF hsub hA.H_dominates_image h_clearable_product cs hβ (chosen_property β hβ) j (h_eq_q _)]
      split_ifs <;> simp
    rw [h1, h2, Finset.sum_union disjoint_d, h3, h4, hψ]
    ring
  have hR : X.R 1 (-(-X.K)) = X.R 2 0 := by
    simp only [Frame.R, neg_neg, one_smul, two_smul, add_zero]
  have hf : ∀ j, ∃ f : F, ∀ y : valuation_subring_data_reduced_basis_valuation Ω F, y.upper_tail_sup (X.K y) (f - (E.place_product_bound y.R j - def_witt_product_neg_z X M P io D cs (M.sp y) j)) := by
    intro j
    obtain ⟨f, opaque_X_property_from_group_data, hout⟩ := (hC.dual_height_monotonicity_statement Ω F X (-X.K) box_kernel_intersection
      (fun y => E.place_product_bound y.R j - def_witt_product_neg_z X M P io D cs (M.sp y) j)).2 fun q hq => q_in_relation j q (hR ▸ hq)
    refine ⟨f, fun y => ?_⟩
    by_cases hy : y ∈ box_kernel_intersection
    · simpa using opaque_X_property_from_group_data y hy
    · have hyx : y ∉ number_field_bounds_and_valuation_estimates := fun h => hy (by simp [box_kernel_intersection, h])
      have h_19 : y ∉ param_ineq := fun h => hy (by simp [box_kernel_intersection, h])
      have h_approx_growth : y ∉ D := fun h => hy (by simp [box_kernel_intersection, h])
      rw [h_shifted_eval y j hyx, zero_sub, sub_neg_eq_add]
      exact hC.multiplicative_to_additive_valuation Ω F y _ _ _ (by simpa using hout y hy)
        (valuation_of_partial_fraction_at_nonbranch X M hC hF hsub cs h_base_change_eq y (h_disjoint_from_y y h_19) h_approx_growth j)
  choose f hf using hf
  refine ⟨f, fun β j => f j + def_witt_product_neg_z X M P io D cs β j, ⟨?_, ?_, ?_⟩⟩
  ·
    intro β y hy j
    have hg0 := hF.nilpotent_index_existence β
    have hinv : y.upper_tail_sup (-(X.K y)) (M.gen X β)⁻¹ := by
      rw [y.iff_le_valuation (inv_ne_zero hg0), y.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio hg0, hF.eval_term β y hy]
    have hsplit : (E.place_product_bound y.R j - (f j + def_witt_product_neg_z X M P io D cs β j)) / M.gen X β =
        -(f j - (E.place_product_bound y.R j - def_witt_product_neg_z X M P io D cs (M.sp y) j)) * (M.gen X β)⁻¹ +
          (def_witt_product_neg_z X M P io D cs (M.sp y) j - def_witt_product_neg_z X M P io D cs β j) / M.gen X β := by
      field_simp
      ring
    rw [hsplit]
    refine hC.multiplicative_to_additive_valuation Ω F y _ _ _ ?_ ?_
    · have := y.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (y.val_neg_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio (hf j y)) hinv
      simpa using this
    · rcases M.over_number_unique hy (M.over_sp_valuation y) with e | e
      · rw [e, sub_self, zero_div]
        exact y.zero_base_valuation_arithmetic_laurent_series _
      · rw [e, negated_gen_full_partial_fraction_step X M hsub hA.H_dominates_image h_clearable_product cs hF.node β j, add_sub_cancel_left]
        split_ifs with h
        · have beta_prime_bound : β ∈ S.count_in_N := h.1.elim (fun h => hsub h) fun h => S.action_membership_equiv.1 (hsub h)
          obtain ⟨-, hx, hy', -⟩ := hF.node β beta_prime_bound
          have hxy := mul_ne_zero hx hy'
          have e2 : M.gen X β / (M.par β * M.par (S.H_dominates_image β)) / M.gen X β = (M.par β * M.par (S.H_dominates_image β))⁻¹ := by
            field_simp
          rw [e2, y.iff_le_valuation (inv_ne_zero hxy), y.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio hxy, hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F y _ _ hx hy',
            hF.clear β beta_prime_bound y hy, hF.clear _ (S.action_membership_equiv.2 beta_prime_bound) y (M.over_iff_conjugation_over.2 hy)]
          simp
        · rw [zero_div]
          exact y.zero_base_valuation_arithmetic_laurent_series _
  ·
    intro β j
    rw [add_sub_cancel_left]
    unfold def_witt_product_neg_z
    rw [add_div]
    refine (M.v β.1).map_add_le ?_ ?_
    · split_ifs with h
      · have beta_prime_bound : β ∈ S.count_in_N := h.1.elim (fun h => hsub h) fun h => S.action_membership_equiv.1 (hsub h)
        obtain ⟨-, hx, -, hxy⟩ := hF.node β beta_prime_bound
        have e2 : partial_fraction_simple_pole X M β / M.gen X β = (M.par β * (M.par β - M.par (S.H_dominates_image β)))⁻¹ := by
          unfold partial_fraction_simple_pole
          have := hF.nilpotent_index_existence β
          field_simp
        rw [e2, map_inv₀, map_mul, hF.par_val_eq_one β,
          Valuation.map_sub_eq_of_lt_left _ (by rw [hF.par_val_eq_one β]; exact hF.valuation_lt_one_6 β beta_prime_bound), hF.par_val_eq_one β]
        simp
      · rw [zero_div, map_zero]
        exact zero_le
    · rw [partial_fraction_sum_over_divisors, Finset.sum_div]
      refine (M.v β.1).map_sum_le fun y hy => ?_
      obtain ⟨-, homogeneous_submodule_as_span⟩ := Finset.mem_filter.1 hy
      have prime_spec_base_iff : M.Over y β := by
        rw [← homogeneous_submodule_as_span]
        exact M.over_sp_valuation y
      have hlt : M.v β.1 (algebraMap Ω F (y.val (M.par β))) < M.v β.1 (M.par β) := by
        rw [hF.ext, hF.par_val_eq_one β]
        exact hF.mid β y prime_spec_base_iff
      have hz : M.v β.1 (M.par β - algebraMap Ω F (y.val (M.par β))) = 1 := by
        rw [Valuation.map_sub_eq_of_lt_left _ hlt, hF.par_val_eq_one β]
      have norm_nonneg_z : M.par β - algebraMap Ω F (y.val (M.par β)) ≠ 0 := fun h => by
        rw [h, map_zero] at hz
        exact zero_ne_one hz
      have e2 : algebraMap Ω F (cs j y) * (M.gen X β / (M.par β - algebraMap Ω F (y.val (M.par β)))) /
          M.gen X β = algebraMap Ω F (cs j y) * (M.par β - algebraMap Ω F (y.val (M.par β)))⁻¹ := by
        have := hF.nilpotent_index_existence β
        field_simp
      rw [e2, map_mul, map_inv₀, hz, inv_one, mul_one, hF.ext]
      exact h_xs_zero j y
  ·
    intro β j
    rw [negated_gen_full_partial_fraction_step X M hsub hA.H_dominates_image h_clearable_product cs hF.node β j]
    ring

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
