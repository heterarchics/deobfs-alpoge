import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

namespace finsupp_trivial_valuation_infinite

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem witt_vector_single_valuation (Q : valuation_subring_data_reduced_basis_valuation k F) : divisor_data.degree_2 (Finsupp.single Q 1 : divisor_data k F) = 1 := by
  unfold divisor_data.degree_2
  exact Finsupp.sum_single_index rfl

private theorem finsupp_single_le_self (E : divisor_data k F) (Q : valuation_subring_data_reduced_basis_valuation k F) :
    E - Finsupp.single Q 1 ≤ E := by
  intro P
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
  split_ifs <;> omega

private theorem finsupp_single_sub_apply_same (E : divisor_data k F) (Q : valuation_subring_data_reduced_basis_valuation k F) :
    (E - Finsupp.single Q 1 : divisor_data k F) Q = E Q - 1 := by
  simp

private theorem finsupp_single_sub_apply_ne (E : divisor_data k F) {P Q : valuation_subring_data_reduced_basis_valuation k F} (h : P ≠ Q) :
    (E - Finsupp.single Q 1 : divisor_data k F) P = E P := by
  simp [Ne.symm h]

variable [alg_closed_char_zero_with_transcendental_ext k F]

private theorem exists_element_in_set_not_in_reduced (hN : rank_decrease_by_one) (hI : valuation_ring_membership_char) (E : divisor_data k F) (Q : valuation_subring_data_reduced_basis_valuation k F)
    (h : 2 * (genus_2 k F : ℤ) ≤ E.degree_2) : ∃ f ∈ bounded_element_submodule k E, f ∉ bounded_element_submodule k (E - Finsupp.single Q 1) := by
  by_contra hc
  push Not at hc
  have q_exists : bounded_element_submodule k E = bounded_element_submodule k (E - Finsupp.single Q 1) :=
    le_antisymm (fun f hf => hc f hf) (frame_rank_monotone hI (finsupp_single_le_self E Q))
  have := hN k F E Q h
  rw [← q_exists] at this
  omega

private theorem element_in_set_not_reduced_characterization (hI : valuation_ring_membership_char) {E : divisor_data k F} {Q : valuation_subring_data_reduced_basis_valuation k F} {f : F}
    (hf : f ∈ bounded_element_submodule k E) (hn : f ∉ bounded_element_submodule k (E - Finsupp.single Q 1)) :
    f ≠ 0 ∧ Q.to_fin_conversion f = -(E Q) := by
  rw [hI k F] at hf hn
  push Not at hn
  obtain ⟨P, hP⟩ := hn
  have hPQ : P = Q := by
    by_contra kernel_nonzero
    apply hP
    rw [finsupp_single_sub_apply_ne E kernel_nonzero]
    exact hf P
  subst hPQ
  have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h0 => hP (Or.inl h0)
  refine ⟨rational_in_zmultiples_implies_zero, ?_⟩
  have h1 := (P.iff_le_valuation rational_in_zmultiples_implies_zero).mp (hf P)
  have h2 : ¬ (-((E - Finsupp.single P 1 : divisor_data k F) P) ≤ P.to_fin_conversion f) := fun h => hP (Or.inr h)
  rw [finsupp_single_sub_apply_same] at h2
  omega

private theorem exists_localizer_at_point (hN : rank_decrease_by_one) (hI : valuation_ring_membership_char) (hM : valuation_multiplicative_reduced_basis_valuation) (E : divisor_data k F)
    (hE : 2 * (genus_2 k F : ℤ) + 1 ≤ E.degree_2) {Q₁ Q₂ : valuation_subring_data_reduced_basis_valuation k F} (kernel_nonzero : Q₁ ≠ Q₂) :
    ∃ q ∈ bounded_element_submodule k E, ∃ q' ∈ bounded_element_submodule k E, q ≠ 0 ∧ q' ≠ 0 ∧
      1 ≤ Q₁.to_fin_conversion (q / q') ∧ Q₂.to_fin_conversion (q / q') ≤ -1 := by
  have hd : ∀ Q : valuation_subring_data_reduced_basis_valuation k F, 2 * (genus_2 k F : ℤ) ≤ (E - Finsupp.single Q 1).degree_2 := by
    intro Q
    rw [divisor_data.degree_sub, witt_vector_single_valuation]
    omega
  obtain ⟨q, hq, ext_implies_cohomological_dimension_growth_bound⟩ := exists_element_in_set_not_in_reduced hN hI (E - Finsupp.single Q₁ 1) Q₂ (hd Q₁)
  obtain ⟨q', hq', hqn'⟩ := exists_element_in_set_not_in_reduced hN hI (E - Finsupp.single Q₂ 1) Q₁ (hd Q₂)
  obtain ⟨zero_character_bounded_denominator, norm_inv_two_rat_le_one⟩ := element_in_set_not_reduced_characterization hI hq ext_implies_cohomological_dimension_growth_bound
  obtain ⟨h_res_eq_zero, h_deriv_ne_zero_3⟩ := element_in_set_not_reduced_characterization hI hq' hqn'
  rw [finsupp_single_sub_apply_ne E (Ne.symm kernel_nonzero)] at norm_inv_two_rat_le_one
  rw [finsupp_single_sub_apply_ne E kernel_nonzero] at h_deriv_ne_zero_3
  have integral_valued_implies_bounded_denominator := (Q₁.iff_le_valuation zero_character_bounded_denominator).mp (((hI k F _ q).mp hq) Q₁)
  have h_valuation_le_2 := (Q₂.iff_le_valuation h_res_eq_zero).mp (((hI k F _ q').mp hq') Q₂)
  rw [finsupp_single_sub_apply_same] at integral_valued_implies_bounded_denominator h_valuation_le_2
  refine ⟨q, frame_rank_monotone hI (finsupp_single_le_self E Q₁) hq, q', frame_rank_monotone hI (finsupp_single_le_self E Q₂) hq',
    zero_character_bounded_denominator, h_res_eq_zero, ?_, ?_⟩
  · rw [Q₁.valuation_div_subtracts hM zero_character_bounded_denominator h_res_eq_zero]
    omega
  · rw [Q₂.valuation_div_subtracts hM zero_character_bounded_denominator h_res_eq_zero]
    omega

private theorem infinite_finsupp_type (h_product_bound_6 : valuation_degree_formula_reduced_basis_valuation) (morphism_evaluation_at_points : valuation_finite_support) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation)
    (hC : valuation_trivial_on_base_reduced_basis_valuation) : Infinite (valuation_subring_data_reduced_basis_valuation k F) := by
  obtain ⟨x, hx, -⟩ := (alg_closed_char_zero_with_transcendental_ext.finite_type_integral_finitely_generated (k := k) (F := F))
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c h =>
    hx (h ▸ isAlgebraic_algebraMap c)
  have : IsAlgClosed k := alg_closed_char_zero_with_transcendental_ext.h_alg_closed (F := F)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ c : k, ∃ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup 1 (x - algebraMap k F c) := by
    intro c
    have kernel_nonzero : x - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hxc c)
    have hy0 : (x - algebraMap k F c)⁻¹ ≠ 0 := inv_ne_zero kernel_nonzero
    have hyc : ∀ d : k, (x - algebraMap k F c)⁻¹ ≠ algebraMap k F d := by
      intro d hd
      apply hxc (d⁻¹ + c)
      have : x - algebraMap k F c = (algebraMap k F d)⁻¹ := by rw [← hd, inv_inv]
      rw [map_add, map_inv₀, ← this]
      ring
    obtain ⟨hfin, total_coeff_degree⟩ := h_product_bound_6 k F _ hyc
    have hpos : 0 < Module.finrank (IntermediateField.adjoin k {(x - algebraMap k F c)⁻¹}) F :=
      Module.finrank_pos
    have hsum : 0 < (property_closed_under_division k (x - algebraMap k F c)⁻¹).derivation_negativity_degree := by
      rw [total_coeff_degree]
      exact_mod_cast hpos
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    have hz : (property_closed_under_division k (x - algebraMap k F c)⁻¹).derivation_negativity_degree = 0 := by
      unfold divisor_data.derivation_negativity_degree Finsupp.sum
      apply Finset.sum_eq_zero
      intro P _
      have hP := cubic_diophantine_bound_for_helper_fn P
      rw [valuation_agrees_with morphism_evaluation_at_points hy0 P, P.valuation_inv_negates hM kernel_nonzero]
      rw [P.iff_le_valuation kernel_nonzero, not_le] at hP
      dsimp only
      omega
    omega
  choose g hg using house_zero_eq_zero_house_function_and_theta_polynomials
  refine Infinite.of_injective g fun c c' h => ?_
  have h1 := hg c
  have h2 := hg c'
  rw [h] at h1
  have h3 := (g c').val_sub_valuation_algebraic_properties_3 hM hA h1 h2
  have h4 : x - algebraMap k F c - (x - algebraMap k F c') = algebraMap k F (c' - c) := by
    rw [map_sub]
    ring
  rw [h4] at h3
  exact (sub_eq_zero.mp ((g c').valuation_algebra_map_one_iff_zero hC h3)).symm

end finsupp_trivial_valuation_infinite

open finsupp_trivial_valuation_infinite in
theorem main_result_prop_o_reduced_basis_valuation : prop_o_sixteen_hypothesis_implication_chain := by
  intro _ prod_ne_zero_3 _ hN hSub hSR h_o_exists hH h_product_bound_6 hI morphism_evaluation_at_points hM hA hC _ k F _ _ _ _ Φ n hn
  set L := IntermediateField.adjoin k
    {f : F | ∃ q ∈ Φ.R n 0, ∃ q' ∈ Φ.R n 0, q' ≠ 0 ∧ f = q / q'}
  have total_coeff_degree : 2 * (genus_2 k F : ℤ) + 1 ≤ (n • Φ.K + 0).degree_2 := by
    rw [add_zero, divisor_data.divisor_smul_coeff, prod_ne_zero_3 k F Φ]
    rcases hn with ⟨rfl, hg⟩ | ⟨rfl, hg⟩ <;> omega
  have : Infinite (valuation_subring_data_reduced_basis_valuation k F) := infinite_finsupp_type h_product_bound_6 morphism_evaluation_at_points hM hA hC
  have hsep : ∀ Q₁ Q₂ : valuation_subring_data_reduced_basis_valuation k F, Q₁ ≠ Q₂ →
      ∃ f ∈ L, f ≠ 0 ∧ 1 ≤ Q₁.to_fin_conversion f ∧ Q₂.to_fin_conversion f ≤ -1 := by
    intro Q₁ Q₂ kernel_nonzero
    obtain ⟨q, hq, q', hq', zero_character_bounded_denominator, h_res_eq_zero, h1, h2⟩ := exists_localizer_at_point hN hI hM _ total_coeff_degree kernel_nonzero
    exact ⟨q / q', IntermediateField.subset_adjoin _ _ ⟨q, hq, q', hq', h_res_eq_zero, rfl⟩,
      div_ne_zero zero_character_bounded_denominator h_res_eq_zero, h1, h2⟩
  obtain ⟨Q₀⟩ := (inferInstance : Nonempty (valuation_subring_data_reduced_basis_valuation k F))
  obtain ⟨Q₁, hQ₁⟩ := Infinite.exists_notMem_finset ({Q₀} : Finset (valuation_subring_data_reduced_basis_valuation k F))
  have hbot : L ≠ ⊥ := by
    intro hb
    obtain ⟨f, h_diff_det_2, rational_in_zmultiples_implies_zero, h1, -⟩ := hsep Q₁ Q₀ (by simpa using hQ₁)
    rw [hb, IntermediateField.mem_bot] at h_diff_det_2
    obtain ⟨c, rfl⟩ := h_diff_det_2
    have hc : c ≠ 0 := by
      rintro rfl
      exact rational_in_zmultiples_implies_zero (map_zero _)
    rw [hC k F Q₁ c hc] at h1
    omega
  by_contra htop
  obtain ⟨supported_by_k, hfin⟩ := hSub k F L hbot
  have := supported_by_k
  have := hfin
  obtain ⟨S, hS, -⟩ := hH k L F
  obtain ⟨Q, hQ⟩ := Infinite.exists_notMem_finset S
  obtain ⟨T, hT, hsum⟩ := hSR k L F (Q.restrict_2 L)
  have pair_second_component : Q ∈ T := (hT Q).1 rfl
  have h_diff_det_hyp : Q.restricted_degree L = 1 := hS Q hQ
  have hrank : 2 ≤ Module.finrank L F := by
    have h1 : 0 < Module.finrank L F := Module.finrank_pos
    have h2 : Module.finrank L F ≠ 1 := fun h =>
      htop (IntermediateField.finrank_eq_one_iff_eq_top.mp h)
    omega
  obtain ⟨Q₂, h_q2_ne_q, kernel_nonzero⟩ : ∃ Q₂ ∈ T, Q₂ ≠ Q := by
    by_contra h
    push Not at h
    have analytic_approx : T = {Q} := Finset.eq_singleton_iff_unique_mem.mpr ⟨pair_second_component, h⟩
    rw [analytic_approx, Finset.sum_singleton, h_diff_det_hyp] at hsum
    omega
  obtain ⟨f, h_diff_det_2, rational_in_zmultiples_implies_zero, h1, h2⟩ := hsep Q Q₂ kernel_nonzero.symm
  have h_equiv_eq : (⟨f, h_diff_det_2⟩ : L) ≠ 0 := fun h => rational_in_zmultiples_implies_zero (congrArg Subtype.val h)
  have r1 := h_o_exists k L F Q ⟨f, h_diff_det_2⟩ h_equiv_eq
  have r2 := h_o_exists k L F Q₂ ⟨f, h_diff_det_2⟩ h_equiv_eq
  rw [(hT Q₂).2 h_q2_ne_q] at r2
  have is_unit_preserved_under_ring_map : algebraMap L F ⟨f, h_diff_det_2⟩ = f := rfl
  rw [is_unit_preserved_under_ring_map] at r1 r2
  rw [h_diff_det_hyp] at r1
  push_cast at r1
  have hr0 : (0 : ℤ) ≤ (Q₂.restricted_degree L : ℤ) := Int.natCast_nonneg _
  nlinarith

end bounded_height_framework.reduced_basis_valuation
