module
public import Proofs.frame_algebraic_independence
public import Proofs.cocycle_pairing_vanishing
public import Proofs.simultaneous_vanishing_lift
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation bounded_height_framework_2.graded_localization_algebra Fintype
open scoped Nat

variable {g M : ℕ}
private theorem approx_extension_along_injection {τ τ' K : Type} [CommRing K] {e : τ' → τ} (he : Function.Injective e) {y : τ → K}
    {x : K} {a b : ℕ} (hab : a ≤ b) (h : bounded_dependence_with_constant a (fun i => y (e i)) x) : bounded_dependence_with_constant b y x := by
  classical
  obtain ⟨H, h_alg_indep_apply, h_second_component_25, aeval_vanishes_2⟩ := h
  have hinj : Function.Injective (Option.map e) := Option.map_injective he
  refine ⟨rename (Option.map e) H, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact fun h0 => h_alg_indep_apply (rename_injective _ hinj (h0.trans (map_zero _).symm))
  · exact (totalDegree_rename_le _ H).trans (h_second_component_25.1.trans hab)
  · rw [support_rename_of_injective hinj,
      Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hinj h]
    simp only [coeff_rename_mapDomain _ hinj]
    exact h_second_component_25.2.trans (Nat.pow_le_pow_right two_pos hab)
  · rw [aeval_rename]
    have hy : ((fun o : Option τ => o.elim x y) ∘ Option.map e) = fun o => o.elim x fun i => y (e i) := by
      funext o
      cases o <;> rfl
    rw [hy]
    exact aeval_vanishes_2

private theorem approximation_lower_bound {τ : Type} (y : τ → complex_extension_type g) (hM : 0 < M) {b : ℕ} (hb : 8 * M ^ 2 ≤ b) :
    bounded_dependence_with_constant b y (global_target_map g M (.inl none)) := by
  classical
  set k := 8 * M ^ 2 with hk
  have transition_matrix_existence : k ≠ 0 := by positivity
  have bounded_integral_power_and_root : root_of_unity_exponential M ^ k = 1 := by
    have h := (Complex.isPrimitiveRoot_exp k transition_matrix_existence).pow_eq_one
    rw [root_of_unity_exponential]
    push_cast [hk] at h ⊢
    exact h
  have kernel_nonzero : (Finsupp.single (none : Option τ) k) ≠ 0 := Finsupp.single_ne_zero.2 transition_matrix_existence
  have hsupp : (X none ^ k - 1 : MvPolynomial (Option τ) ℤ).support = {Finsupp.single none k, 0} := by
    ext m
    simp only [mem_support_iff, coeff_sub, coeff_X_pow, coeff_one, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : Finsupp.single none k = m
    · subst h1
      simp [kernel_nonzero, kernel_nonzero.symm]
    · by_cases h2 : (0 : Option τ →₀ ℕ) = m
      · subst h2
        simp [h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  refine ⟨X none ^ k - 1, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    have := congrArg (fun P : MvPolynomial (Option τ) ℤ => P.support) h0
    simp only [hsupp, support_zero] at this
    exact Finset.insert_ne_empty _ _ this
  · refine (totalDegree_sub _ _).trans ?_
    simp only [totalDegree_X_pow, totalDegree_one]
    omega
  · rw [hsupp, Finset.sum_pair kernel_nonzero]
    calc _ = 2 := by simp [coeff_X_pow, coeff_one, kernel_nonzero, kernel_nonzero.symm]
      _ ≤ 2 ^ b := Nat.le_self_pow (by omega) 2
  · simp only [map_sub, map_pow, aeval_X, map_one, Option.elim, global_target_map, Sum.elim_inl]
    rw [AlgHom.commutes, ← map_pow, bounded_integral_power_and_root, map_one, sub_self]

theorem exists_nonzero_frame_large_M (h : ideal_radical_nonvanishing g M) :
    (∃ f : Frame g M, frame_polynomial_gaussian_theta_transformations M f ≠ 0) ∧ ∃ E : Fin g → derivation_rank_kernel_structure g M, frame_determinant_element M E ≠ 0 := by
  obtain ⟨t, ht⟩ := positive_definite_set_nonempty (g := g)
  obtain ⟨x₀, h_inv_matrix, term_lhuwdg⟩ := extend_invertible_matrix (g := g) ht 1
  obtain ⟨σ, hσ, hστ⟩ := h.2 _ ht
  let ev : generated_subalgebra_closure g M →+* ℂ :=
    (bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x₀).toRingHom.comp (generated_subalgebra_closure g M).val.toRingHom
  have h_eval_specialize_eq : ev (product_over_parity_maps M σ) ≠ 0 := by
    change bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x₀ (product_over_parity_maps M σ).1 ≠ 0
    rw [product_over_parity_maps, SubmonoidClass.coe_finsetProd, map_prod]
    rw [product_theta_series_over_sigma] at hστ
    convert hστ using 1
    refine Finset.prod_congr rfl fun s _ => ?_
    change (theta_series_with_characteristic M (σ s)).1 x₀ = _
    rw [eval_of_single_coefficient, term_lhuwdg, h_inv_matrix, one_mul]
  have key : ∀ {ι : Type} (v : ι → generated_subalgebra_closure g M),
      product_over_parity_maps M σ ∈ (Ideal.span (Set.range v)).radical → ∃ i, (v i : localized_ring_gaussian_theta_transformations g) ≠ 0 := by
    intro ι v hx
    by_contra ratio_le_sum_cross
    push Not at ratio_le_sum_cross
    have hle : Ideal.span (Set.range v) ≤ RingHom.ker ev :=
      Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simp [ev, ratio_le_sum_cross i])
    exact h_eval_specialize_eq ((RingHom.ker_isPrime ev).radical_le_iff.2 hle hx)
  exact ⟨key _ (h.1 σ hσ).1, key _ (h.1 σ hσ).2⟩

theorem lift_implies_sizedness_holds : lift_implies_simultaneous_vanishing_lift := by
  intro G G' hL g M s cone_satisfaction_2 hs hR
  obtain ⟨hg2, hM, -, -, -, -, -, hTR, -⟩ := cone_satisfaction_2
  have hG : good_basis_data G := hL.1
  obtain ⟨⟨f, hf⟩, ⟨E, hE⟩⟩ := exists_nonzero_frame_large_M hTR
  obtain ⟨c, hy⟩ := exists_algebraic_independent_extension_simultaneous_vanishing_lift hM hf hE
  have hMs : M ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have hgs : g ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have h2s : 2 ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have h1 : 1 ≤ G^[1] s := hG.up (i := 0) (by simp only [Function.iterate_zero, id]; omega) (by norm_num)
  have hMg : M ^ g ≤ G^[1] s := hG.two_pow_q_le_C hMs hgs
  have hgg : g * g ≤ G^[1] s := hG.valuation_mul_mono hgs hgs
  have h_module_ext : Fintype.card (derivation_rank_kernel_structure g M) ≤ G^[2] s := by
    have : Fintype.card (derivation_rank_kernel_structure g M) = M ^ g * M ^ g := by simp [derivation_rank_kernel_structure]
    rw [this]
    exact hG.valuation_mul_mono hMg hMg
  have term_tilxlf : Fintype.card (upper_triangle_indices g) ≤ g * g :=
    (Fintype.card_subtype_le _).trans (by simp)
  have hBI : Fintype.card (extended_domain_as_option g) ≤ G^[2] s := by
    rw [Fintype.card_option]
    exact hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (term_tilxlf.trans hgg) h1
  have h_extra_hypothesis_5 : Fintype.card (Frame g M) ≤ G^[3] s := by
    rw [Fintype.card_fun]
    exact hG.two_pow_q_le_C h_module_ext hBI
  have h_extra_65 : Fintype.card (Fin g → derivation_rank_kernel_structure g M) ≤ G^[3] s := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.two_pow_q_le_C h_module_ext (hG.up hgs (by norm_num))
  have card_kernel_bound : Fintype.card (derivation_rank_kernel_structure g M) ≤ G^[3] s := hG.up h_module_ext (by norm_num)
  have hτ : Fintype.card (extended_domain_as_option g ⊕ Fin (g + 1)) ≤ G^[3] s := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hBI (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up hgs (by norm_num)) (hG.up h1 (by norm_num)))
  have hι : Fintype.card (Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M)) ⊕
      derivation_rank_kernel_structure g M) ≤ G^[7] s := by
    simp only [Fintype.card_sum, Fintype.card_option]
    have h4 := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h_extra_hypothesis_5 h_extra_65
    have h5 := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up card_kernel_bound (by norm_num)) h4
    have reduction_coordinate_height_dichotomy := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h5 (hG.up h1 (by norm_num))
    exact hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings reduction_coordinate_height_dichotomy (hG.up card_kernel_bound (by norm_num))
  have bounded_integral_power_and_root : 8 * M ^ 2 ≤ G^[3] s :=
    hG.valuation_mul_mono ((by norm_num : 8 ≤ 1000).trans (hG.thousand_le_double_iterate s)) (hG.up (hG.two_pow_q_le_C hMs h2s) (by norm_num))
  have hsG : s ≤ G' s := hL.le (i := 0) (by simp) (by norm_num)
  refine ⟨extended_domain_as_option g ⊕ Fin (g + 1), inferInstance, _, hy, hL.le hτ (by norm_num), hL.le hι (by norm_num), ?_⟩
  rintro ((_ | o) | a)
  · exact approximation_lower_bound _ hM (hL.le bounded_integral_power_and_root (by norm_num))
  · exact approx_extension_along_injection Sum.inl_injective hsG (sum_property_inl_some hR f o)
  · exact approx_extension_along_injection Function.injective_id hsG (mixed_sum_property hR f c a)

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
