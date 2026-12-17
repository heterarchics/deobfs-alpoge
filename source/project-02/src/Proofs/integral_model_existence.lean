import Proofs.hypothesis_implication_chain_2

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure.integral_model_existence
open integral_covering_and_lifting
open HahnSeries (single)

private theorem integral_coeff_exists (hS : coefficient_bundle.main_structure_prop) {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g : ℕ} (hg : 0 < g) (h_j_bound_5 : IsUnit (small g : O)) {E : step_function_structure_matrix_step_filtration_foundations K g} (hE : E.good_hypotheses)
    {z : ℕ → K⸨X⸩} (hz : good_sequence_definition g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), coeffs_in_set_up_to_degree ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j))
    (h : ℕ) (hh : h < 2 * g) : ∃ a ≠ (0 : K), bounded_support_step ((algebraMap O K).range : Set K) (a • E.f h) := by
  classical
  have h_is_unit_small : IsUnit (small g : (algebraMap O K).range) := by
    simpa using h_j_bound_5.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E hg h_is_unit_small hE).1 z hz hzw
  by_cases sieve_nonzero_cond : h ∈ E.cardinality_delta_norm_bounds
  · refine ⟨1, one_ne_zero, fun n => ?_⟩
    rw [hE.zero h sieve_nonzero_cond, smul_zero, HahnSeries.coeff_zero]
    exact Subring.zero_mem _
  · obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O)
      ((Finset.range (2 * g * (2 * g + 1) + 1)).image fun w : ℕ => (E.f h).coeff ((w : ℤ) - (2 * g : ℕ)))
    have corollary_Q : algebraMap O K (b : O) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    refine ⟨algebraMap O K (b : O), corollary_Q, ?_⟩
    have hmem : E.f h ∈ E.ring := Algebra.subset_adjoin (Set.mem_range_self h)
    refine hgen.2 _ (subalgebra_closed_under_smul_from_base _ _ hmem) ?_ ?_
    · intro n hn
      rw [HahnSeries.coeff_smul]
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
      have hm : m ∉ E.cardinality_delta_norm_bounds := fun hm => by
        have := (hE.range m hm).2
        omega
      rw [hE.valuation_subring_span_decomposition h sieve_nonzero_cond m hm]
      simp [show m ≠ h by omega]
    · intro w hw
      rw [HahnSeries.coeff_smul]
      obtain ⟨x, hx⟩ := hb _ (Finset.mem_image.2 ⟨w, Finset.mem_range.2 (by omega), rfl⟩)
      refine ⟨x, ?_⟩
      rw [hx, Algebra.smul_def]
      rfl


private theorem single_coeff_extract {R : Type} [CommRing R] (p : ℕ → R) (k : ℕ) :
    gen_element_of_index_schanuel_main_existence p (single (-(k : ℤ)) 1) = p k := by
  unfold gen_element_of_index_schanuel_main_existence
  rw [finsum_eq_single _ k]
  · simp
  · intro l hl
    rw [HahnSeries.coeff_single_of_ne (by omega), zero_mul]

private theorem associated_unique {R : Type} [CommRing R] {g : ℕ} {C C' C'' : step_function_structure_matrix_step_filtration_foundations R g} {μ : Rˣ}
    (h' : C.scale_constraints μ C') (h'' : C.scale_constraints μ C'') : C' = C'' := by
  cases C' with
  | mk G' f' =>
  cases C'' with
  | mk G'' f'' =>
  obtain ⟨rfl, h1⟩ := h'
  obtain ⟨rfl, h2⟩ := h''
  congr 1
  funext j
  ext n
  have a := h1 j (n + j)
  have b := h2 j (n + j)
  simp only [step_function_structure_matrix_step_filtration_foundations.c, add_sub_cancel_right] at a b
  rw [a, b]


theorem integral_model_existence_2 (main_hypothesis_bundle_assembled : core_hypotheses_bundle) (embedding_structure_valuation_independence_properties : embedding_structure_sieve_bilinear_intersection_axioms) (himplies_nf_data : number_field_data_structure_number_field_p_adic_transfer_2)
    (implication_a_b_to_e_2 : matrix_completeness_property) (birational_main_implication : discrete_valuation_ring_lifting)
    {O K ι : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g n : ℕ} (hg : 0 < g) (h_j_bound_5 : IsUnit (small g : O)) {M : extended_curve_data K g n}
    {M' : ι → extended_curve_data K g n} (hM : M.good_hypotheses) (group_action_jet_smoothness : M.parametrizes_all M') {E : extended_curve_data K g n} (hE : E.good_hypotheses) {ν : Kˣ}
    {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : M.matroid_isomorphism E ν Φ) {z : ℕ → K⸨X⸩} (hz : good_sequence_definition g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), coeffs_in_set_up_to_degree ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j))
    (complex_sign_to_zmod2 : ∀ i, E.val i (2 * g) ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : extended_curve_data O g n), D.good_hypotheses ∧ (M' a).scale_constraints ν (D.map (algebraMap O K)) := by
  classical
  have hS := main_hypothesis_bundle_assembled.cells.height_with_iff
  have h_is_unit_small : IsUnit (small g : (algebraMap O K).range) := by
    simpa using h_j_bound_5.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E.tostep_function_structure_matrix_step_filtration_foundations hg h_is_unit_small hE.1).1 z hz hzw
  obtain ⟨D₀, h_eventually_2, mv_poly_bounded, -⟩ := main_hypothesis_bundle_assembled.cells.model O K g E.tostep_function_structure_matrix_step_filtration_foundations hg hE.1
    (fun j hj => by
      have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      exact ⟨z j, (hz.2 j hj').1, (hz.2 j hj').2, hgen.1 j hj'⟩)
    (fun h hh => integral_coeff_exists hS hg h_j_bound_5 hE.1 hz hzw h hh)
  have h_d0_pair : (D₀.map (algebraMap O K)).good_hypotheses :=
    ((hS.ring_span_char O g D₀ h_eventually_2).2.2.2.2.2.1 K (algebraMap O K)).1
  have hiso : E.tostep_function_structure_matrix_step_filtration_foundations.matroid_isomorphism (D₀.map (algebraMap O K)) 1 AlgEquiv.refl := by
    refine ⟨(hS.jacobian_groupoid_props K).1, ?_⟩
    rw [mv_poly_bounded]
    exact Subalgebra.map_id _
  have h2g : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have existence_special_eigenvector : ∀ i, ∃ p₀ : ℕ → O, is_cone_point D₀ p₀ ∧
      ∀ j, E.val i j = gen_element_of_index_schanuel_main_existence (algebraMap O K ∘ p₀) ((AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (E.f j)) := by
    intro i
    have hPL := (embedding_structure_valuation_independence_properties K g E.tostep_function_structure_matrix_step_filtration_foundations hE.1).2 (E.val i) (hE.2 i)
    obtain ⟨⟨p', ⟨hp', h_prime_exists⟩, -⟩, h_intro_var_30⟩ := hPL.2.2.2.2.2 _ 1 AlgEquiv.refl h_d0_pair hiso
    have h_p_eq_val : p' (2 * g) = E.val i (2 * g) := by
      have h := h_intro_var_30 p' hp' h_prime_exists (z (2 * g)) (hz.2 (2 * g) h2g).1
      rw [hz.1] at h
      change _ = gen_element_of_index_schanuel_main_existence p' (single (-((2 * g : ℕ) : ℤ)) 1) at h
      rw [single_coeff_extract, single_coeff_extract] at h
      exact h.symm
    have hmonic : leading_term_at_k (2 * g) (D₀.f (2 * g)) := (hS.ring_span_char O g D₀ h_eventually_2).2.1 (2 * g) le_rfl
    have forall_symmetric_matrix : gen_element_of_index_schanuel_main_existence p' ((D₀.f (2 * g)).map (algebraMap O K)) ∈ (algebraMap O K).range := by
      have h := ((embedding_structure_valuation_independence_properties K g _ h_d0_pair).2 p' hp').2.1 (2 * g)
      change gen_element_of_index_schanuel_main_existence p' ((D₀.map (algebraMap O K)).f (2 * g)) ∈ _
      rw [h, h_p_eq_val]
      exact complex_sign_to_zmod2 i
    obtain ⟨p₀, hp₀, h_prime_bound_2⟩ := himplies_nf_data O K g (2 * g) D₀ p' (D₀.f (2 * g)) h_eventually_2 hp' (by omega)
      (Algebra.subset_adjoin ⟨_, rfl⟩) hmonic forall_symmetric_matrix
    exact ⟨p₀, hp₀, fun j => by rw [h_prime_bound_2]; exact h_prime_exists j⟩
  choose P hP hPe using existence_special_eigenvector
  let D : extended_curve_data O g n := ⟨D₀, P⟩
  have h_etale_chart_2 : D.good_hypotheses := ⟨h_eventually_2, hP⟩
  have h_sum_le_height : (D.map (algebraMap O K)).good_hypotheses := ((implication_a_b_to_e_2 O g n D hg h_etale_chart_2).2.2.2.2.2.2 K (algebraMap O K)).1
  have h_one_le_pow_5 : E.matroid_isomorphism (D.map (algebraMap O K)) 1 AlgEquiv.refl := ⟨hiso, hPe⟩
  have h_det_eq_d := ((implication_a_b_to_e_2 K g n M hg hM).2.2.2.1 E ν Φ hE hΦ).2.2.2 _ 1 AlgEquiv.refl h_sum_le_height h_one_le_pow_5
  rw [mul_one] at h_det_eq_d
  obtain ⟨a, D', -, hD', hs, -⟩ := birational_main_implication O K ι g n M M' D ν _ hg h_j_bound_5 hM group_action_jet_smoothness h_etale_chart_2 h_det_eq_d
  exact ⟨a, D', hD', hs⟩

theorem integral_model_with_equiv_dvr (main_hypothesis_bundle_assembled : core_hypotheses_bundle) (embedding_structure_valuation_independence_properties : embedding_structure_sieve_bilinear_intersection_axioms) (himplies_nf_data : number_field_data_structure_number_field_p_adic_transfer_2)
    (implication_a_b_to_e_2 : matrix_completeness_property) (birational_main_implication : discrete_valuation_ring_lifting)
    {O K ι : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g n : ℕ} (hg : 0 < g) (h_j_bound_5 : IsUnit (small g : O)) {M : extended_curve_data K g n}
    {M' : ι → extended_curve_data K g n} {μ : Kˣ} (hM : M.good_hypotheses) (group_action_jet_smoothness : M.parametrizes_all M') (a₀ : ι)
    (ha₀ : ∀ p ∈ tail_index_range g n, (μ : K) ^ p.masked_perturbed_ratio_flat_main_constructions * (M' a₀).indicator_map p ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : extended_curve_data O g n) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), D.good_hypotheses ∧ (M' a).scale_constraints μ (D.map (algebraMap O K)) ∧
      M.matroid_isomorphism (D.map (algebraMap O K)) μ Φ := by
  have hS := main_hypothesis_bundle_assembled.cells.height_with_iff
  obtain ⟨b, ⟨hcs, frame_derivative_formula, Φ₁, hΦ₁, -⟩⟩ := group_action_jet_smoothness.1 a₀
  obtain ⟨E, Φ₂, h_eval_eq_15, h_trans_3, h_eisenstein_data, -⟩ := (implication_a_b_to_e_2 K g n (M' a₀) hg frame_derivative_formula).2.1 μ
  obtain ⟨E', -, -, h_eval_nonzero_3, -, -, -, h_extension_3, -⟩ := (hS.ring_span_char K g (M' a₀).tostep_function_structure_matrix_step_filtration_foundations frame_derivative_formula.1).2.2.2.2.1 μ
  have h_special_derivation : (M' a₀).tostep_function_structure_matrix_step_filtration_foundations.scale_constraints μ E.tostep_function_structure_matrix_step_filtration_foundations := ⟨h_trans_3.1, fun j w => h_trans_3.2 (Sum.inl (j, w))⟩
  have h_nonneg_13 : E.tostep_function_structure_matrix_step_filtration_foundations.sub_equiv_mapped_inductive := by
    rw [associated_unique h_special_derivation h_eval_nonzero_3]
    exact h_extension_3 hcs.2.1
  have hb_applied := hS.ring_span_char K g E.tostep_function_structure_matrix_step_filtration_foundations h_eval_eq_15.1
  have hchain : good_sequence_definition g E.ring E.f :=
    ⟨h_nonneg_13.1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, hb_applied.2.1 j (Set.mem_Icc.1 hj).1⟩⟩
  have hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
      coeffs_in_set_up_to_degree ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (E.f j) := by
    intro j hj w hw
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have := (hb_applied.2.1 j (Set.mem_Icc.1 hj).1).1
      simp only [Nat.cast_zero, zero_sub]
      rw [this]
      exact Subring.one_mem _
    · have hmem : (Sum.inl (j, (w : ℤ)) : index_type_resolution_approximation_system n) ∈ tail_index_range g n := by
        rw [tail_index_range, Finset.inl_mem_disjSum, integral_covering_and_lifting.tail_index_range, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨Set.mem_Icc.1 hj, by dsimp only; omega, by dsimp only; exact_mod_cast hw⟩
      have h1 : E.c j (w : ℤ) = _ := h_trans_3.2 (Sum.inl (j, (w : ℤ)))
      have h2 := ha₀ _ hmem
      change E.c j (w : ℤ) ∈ _
      rw [h1, Units.val_zpow_eq_zpow_val]
      exact h2
  have h_intro_var_30 : ∀ i, E.val i (2 * g) ∈ (algebraMap O K).range := by
    intro i
    have hmem : (Sum.inr (i, 2 * g) : index_type_resolution_approximation_system n) ∈ tail_index_range g n := by
      rw [tail_index_range, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc]
      exact ⟨Finset.mem_univ _, le_rfl, by omega⟩
    have h1 : E.val i (2 * g) = _ := h_trans_3.2 (Sum.inr (i, 2 * g))
    rw [h1, Units.val_zpow_eq_zpow_val]
    exact ha₀ _ hmem
  have h_one_le_max := ((implication_a_b_to_e_2 K g n M hg hM).2.2.2.1 (M' a₀) 1 Φ₁ frame_derivative_formula hΦ₁).2.2.2 E μ Φ₂ h_eval_eq_15 h_eisenstein_data
  rw [one_mul] at h_one_le_max
  obtain ⟨a, D, hD, hDs⟩ := integral_model_existence_2 main_hypothesis_bundle_assembled embedding_structure_valuation_independence_properties himplies_nf_data implication_a_b_to_e_2 birational_main_implication hg h_j_bound_5
    hM group_action_jet_smoothness h_eval_eq_15 h_one_le_max hchain hzw h_intro_var_30
  obtain ⟨b', ⟨-, hv', Φ₃, hΦ₃, -⟩⟩ := group_action_jet_smoothness.1 a
  obtain ⟨M'', h_smoothness_6, h_m_prop, h_matroid_closure, h_j_lower_bound, -⟩ := (implication_a_b_to_e_2 K g n (M' a) hg hv').2.1 μ
  have heq : M'' = D.map (algebraMap O K) := (implication_a_b_to_e_2 K g n (M' a) hg hv').2.2.1 μ _ _ h_matroid_closure hDs
  subst heq
  have h_det_eq_d := ((implication_a_b_to_e_2 K g n M hg hM).2.2.2.1 (M' a) 1 Φ₃ hv' hΦ₃).2.2.2 _ μ h_smoothness_6 h_m_prop h_j_lower_bound
  rw [one_mul] at h_det_eq_d
  exact ⟨a, D, _, hD, hDs, h_det_eq_d⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure.integral_model_existence
