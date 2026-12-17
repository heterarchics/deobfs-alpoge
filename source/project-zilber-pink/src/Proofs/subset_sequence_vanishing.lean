import Mathlib
import Proofs.galois_matrix_data

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.GL.subset_sequence_equivalence_properties

noncomputable section

open Filter Topology ideal_geometry_conjectures.F ideal_geometry_conjectures.GL

theorem eventually_nonempty_stratum {α : Type} {T : ℕ → ℝ} {S : finite_set_sequence α} (hT : spectral_decomposition_core T) (hB : growth_param_conditions T S) :
    ∀ᶠ m in good_element_structure_graded_factorization_step, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  refine h.mono fun m hm => ?_
  have h1 : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith [hT.2 m]) η
  have h2 : (0 : ℝ) < ((S m).card : ℝ) := lt_of_lt_of_le h1 hm
  exact Finset.card_pos.mp (by exact_mod_cast h2)

theorem relation_transitive_subset_sequence_equivalence_properties {α : Type} {S₁ S₂ S₃ : finite_set_sequence α} (h₁ : good_decomposition_data_basis_existence_decomposition S₁ S₂) (h₂ : good_decomposition_data_basis_existence_decomposition S₂ S₃) :
    good_decomposition_data_basis_existence_decomposition S₁ S₃ :=
  fun m => (h₁ m).trans (h₂ m)

theorem property_preserved_under_equivalence_analytic_polynomial_strata {D : quaternion_structure} {T : ℕ → ℝ} {N : ℕ → Fin D.n → ℕ} {S S' : finite_set_sequence_pair D.n 0} {g : gl_poly_matrix D.n}
    (h : diophantine_sieve_existence D T N S g) (hs : good_decomposition_data_basis_existence_decomposition S' S) : diophantine_sieve_existence D T N S' g :=
  holds_respects_refinement h hs

theorem bounded_degree_preserved_under_equivalence {n δ : ℕ} {S S' : finite_set_sequence_pair n 0} {g : gl_poly_matrix n} {J : Finset (holomorphic_function n)}
    (h : bounded_degree_vanishing_gluing_data_and_stability δ S g J) (hs : good_decomposition_data_basis_existence_decomposition S' S) : bounded_degree_vanishing_gluing_data_and_stability δ S' g J :=
  h.mono fun m ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3, fun x hx => h4 x (hs m hx)⟩

theorem property_monotone_in_delta {n δ δ' : ℕ} {S : finite_set_sequence_pair n 0} {g : gl_poly_matrix n} {J : Finset (holomorphic_function n)}
    (h : bounded_degree_vanishing_gluing_data_and_stability δ S g J) (hd : δ ≤ δ') : bounded_degree_vanishing_gluing_data_and_stability δ' S g J :=
  h.mono fun _ ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3.trans hd, h4⟩

theorem property_respects_equivalence_subset_sequence_equivalence_properties_4 {n : ℕ} {S S' : finite_set_sequence_pair n 0} {g : gl_poly_matrix n} {J : Finset (holomorphic_function n)}
    (h : some_degree_vanishing S g J) (hs : good_decomposition_data_basis_existence_decomposition S' S) : some_degree_vanishing S' g J := by
  obtain ⟨δ, hδ⟩ := h
  exact ⟨δ, bounded_degree_preserved_under_equivalence hδ hs⟩

theorem codimension_property_preserved_under_equivalence {n k : ℕ} {S S' : finite_set_sequence_pair n 0} {g : gl_poly_matrix n} (h : vanishing_on_large_subsets S g k)
    (hs : good_decomposition_data_basis_existence_decomposition S' S) : vanishing_on_large_subsets S' g k := by
  obtain ⟨δ, hδ, left_kernel_of_one_minus_eps⟩ := h
  exact ⟨δ, hδ, fun J height_sum_bound_6 => bounded_degree_preserved_under_equivalence (left_kernel_of_one_minus_eps J height_sum_bound_6) hs⟩

theorem relation_preserved_under_substructure {n : ℕ} {S S' : finite_set_sequence_pair n 0} {g : gl_poly_matrix n}
    {Pm : holomorphic_function n → ℕ → MvPolynomial (holomorphic_function n) ℂ} {eisenstein_lambert_series : Finset (holomorphic_function n)} (h : nonvanishing_after_removal S g Pm eisenstein_lambert_series)
    (hs : good_decomposition_data_basis_existence_decomposition S' S) : nonvanishing_after_removal S' g Pm eisenstein_lambert_series :=
  fun j hj => (h j hj).mono fun m hm => ⟨hm.1, fun x hx => hm.2 x (hs m hx)⟩

theorem gl_condition2_preserved_under_substructure {D : quaternion_structure} {T : ℕ → ℝ} {S S' : finite_set_sequence_pair D.n 0} {g : gl_poly_matrix D.n} {I : Finset (Fin D.n)}
    {twisted_section indicator_vec : ℕ → Fin D.n → ℤ} (h : fundamental_strip D T S g I twisted_section indicator_vec) (hs : good_decomposition_data_basis_existence_decomposition S' S) :
    fundamental_strip D T S' g I twisted_section indicator_vec :=
  ⟨h.1, h.2.1, holds_respects_refinement h.2.2 hs⟩

theorem growth_bound_contradiction {n : ℕ} {T : ℕ → ℝ} {S : finite_set_sequence_pair n 0} {g : gl_poly_matrix n} (hT : spectral_decomposition_core T) (hB : growth_param_conditions T S)
    (h : some_degree_vanishing S g ∅) : False := by
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨m, ⟨G, h_min_spec, h_group, -, h_last_component_5⟩, ⟨x, hx⟩⟩ := (hδ.and (eventually_nonempty_stratum hT hB)).exists
  have hC : G = MvPolynomial.C (G.coeff 0) :=
    MvPolynomial.vars_eq_empty_iff_eq_C.mp (Finset.subset_empty.mp h_group)
  have hz := h_last_component_5 x hx
  rw [hC, MvPolynomial.eval_C] at hz
  apply h_min_spec
  rw [hC, hz, map_zero]

theorem gl_main_theorem_instance_1 : ideal_geometry_conjectures.GL.gl_main_implication := by
  intro iterated_power_tower_bounded_height_finiteness integer_null_vector_existence_result pf pc h_degree_bound_38 h_intro_var_58 h_aux_11 h_intro_114 n1 degree_triple eta2_over_eta3_cubed h_param_18 h_zeta_dependence analytic_zeta_polynomial_dependence_result zeta_dependence_2 h_extra_hypothesis_7 zeta_dependence h_extra_param_3 h_main_result_14 D T N S g k eisenstein_lambert_series hT hR hB hK hk
  subst hk
  classical
  obtain ⟨S1, hs1, hB1, hc1⟩ := zeta_dependence pf D T N S g eisenstein_lambert_series.card eisenstein_lambert_series hT hR hB hK rfl
  have hR1 := property_preserved_under_equivalence_analytic_polynomial_strata hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, total_coeff_degree, h_homogeneous_in_set, hlc⟩
  · refine ⟨S1, hs1, hB1, ?_, Or.inl hrel⟩
    rcases Nat.eq_zero_or_pos eisenstein_lambert_series.card with h0 | h0
    · exfalso
      rw [Finset.card_eq_zero] at h0
      subst h0
      exact growth_bound_contradiction hT hB1 hrel
    · exact h0
  obtain ⟨extended_structure_polynomial_ring_hom_triangulation, Ti, pfaffian_as_determinant_of_submatrix, etale_lifting_3, hTi, triangulation_remainder⟩ := h_intro_var_58 pf D T N S1 g hT hR1 hB1
  have valuation_compat := property_preserved_under_equivalence_analytic_polynomial_strata hR1 pfaffian_as_determinant_of_submatrix
  have norm_inv_two_complex_le_one := h_aux_11 D T N extended_structure_polynomial_ring_hom_triangulation g Ti hT valuation_compat hTi triangulation_remainder
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin D.n), ∀ i, i ∈ I ↔ D.a i ∈ Ti :=
    ⟨Finset.univ.filter (fun i => D.a i ∈ Ti), fun i => by simp⟩
  have hI2 : is_pull_family extended_structure_polynomial_ring_hom_triangulation (fun m x => ∀ i ∈ I,
      g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) :=
    holds_monotone norm_inv_two_complex_le_one fun m x hx i hi => (hx i).1 ((hI i).mp hi)
  obtain ⟨sl2_triple_structure_matrix_determinant_diophantine_approximation, twisted_section, indicator_vec, h_unit_valuation, p_adic_instances, h_final_witness⟩ := h_intro_114 pf pc h_degree_bound_38 D T N extended_structure_polynomial_ring_hom_triangulation g I hT valuation_compat etale_lifting_3 hI2
  have valuation_compat_expansion := property_preserved_under_equivalence_analytic_polynomial_strata valuation_compat h_unit_valuation
  have commutator_condition : fundamental_strip D T sl2_triple_structure_matrix_determinant_diophantine_approximation g I twisted_section indicator_vec := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hI, hI, D.h_idempotent_11 i]
    · rw [Finset.disjoint_left]
      intro i h_upper_bound_12 upper_bound_complexity_degree_bounds
      have h_mem_subring : D.a i ∈ spec_condition_a D := hTi ((hI i).mp h_upper_bound_12)
      obtain ⟨m, hm, ⟨x, hx⟩⟩ := (valuation_compat.and (eventually_nonempty_stratum hT etale_lifting_3)).exists
      have hz := (hm x hx).1.2.2.2 i
      have hai : D.a i = i := (hz.2.2.2.2.2 upper_bound_complexity_degree_bounds).1
      have hn := (Finset.mem_filter.mp h_mem_subring).2.2
      rw [hai] at hn
      exact hn upper_bound_complexity_degree_bounds
    · refine ((holds_respects_refinement norm_inv_two_complex_le_one h_unit_valuation).and h_final_witness).mono fun m hm x hx i => ⟨fun hi => ?_, fun hi => ?_⟩
      · exact ⟨((hm.1 x hx i).1 ((hI i).mp hi)).1, (hm.2 x hx i hi).1, (hm.2 x hx i hi).2⟩
      · exact (hm.1 x hx i).2 (fun h => hi ((hI i).mpr h))
  obtain ⟨group_element_matrix_bound, h_matroid_closure, integrality_adjoint_kernel, h_matroid_closure_2⟩ := n1 D.n T sl2_triple_structure_matrix_determinant_diophantine_approximation p_adic_instances
  have r_ge_four := property_preserved_under_equivalence_analytic_polynomial_strata valuation_compat_expansion h_matroid_closure
  obtain ⟨ring_hom_row_transfer, h_degree_triple_prop, chain_link, gram_det⟩ := degree_triple pf D T N group_element_matrix_bound g hT r_ge_four integrality_adjoint_kernel h_matroid_closure_2
  have prop_preserved_equiv := property_preserved_under_equivalence_analytic_polynomial_strata r_ge_four h_degree_triple_prop
  have h_total_coeff_degree : loc_stability T ring_hom_row_transfer := loc_stability_transitive h_matroid_closure_2 h_degree_triple_prop chain_link
  have h_loc_eq : Loc T ring_hom_row_transfer = Loc T group_element_matrix_bound := h_matroid_closure_2 ring_hom_row_transfer h_degree_triple_prop chain_link
  have h_condition2_preserved := gl_condition2_preserved_under_substructure commutator_condition (relation_transitive_subset_sequence_equivalence_properties h_degree_triple_prop h_matroid_closure)
  have h_subset_seq_2 : good_decomposition_data_basis_existence_decomposition ring_hom_row_transfer S1 := relation_transitive_subset_sequence_equivalence_properties h_degree_triple_prop (relation_transitive_subset_sequence_equivalence_properties h_matroid_closure (relation_transitive_subset_sequence_equivalence_properties h_unit_valuation pfaffian_as_determinant_of_submatrix))
  obtain ⟨ackermann_dominating_class, period_domain_seminorm_axiom_bundle, h_dual_pair_2, h_dual_bound, hF⟩ := eta2_over_eta3_cubed pf pc D T N ring_hom_row_transfer g I twisted_section indicator_vec hT prop_preserved_equiv chain_link h_condition2_preserved
    (fun j hj => gram_det j (by rwa [h_loc_eq] at hj)) Pm δ total_coeff_degree (fun e => holds_respects_refinement (h_homogeneous_in_set e) h_subset_seq_2)
  have valuation_compat_state := property_preserved_under_equivalence_analytic_polynomial_strata prop_preserved_equiv h_dual_pair_2
  have subset_seq_transitive : good_decomposition_data_basis_existence_decomposition ackermann_dominating_class S1 := relation_transitive_subset_sequence_equivalence_properties h_dual_pair_2 h_subset_seq_2
  have h_subset_seq : good_decomposition_data_basis_existence_decomposition ackermann_dominating_class S := relation_transitive_subset_sequence_equivalence_properties subset_seq_transitive hs1
  let h_k_bound_2 : Fin eisenstein_lambert_series.card → holomorphic_function D.n := fun i => ((eisenstein_lambert_series.equivFin.symm i : eisenstein_lambert_series) : holomorphic_function D.n)
  have hJi : Function.Injective h_k_bound_2 := Subtype.val_injective.comp eisenstein_lambert_series.equivFin.symm.injective
  have h_image_eq_series : Finset.univ.image h_k_bound_2 = eisenstein_lambert_series := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (eisenstein_lambert_series.equivFin.symm i).2
    · intro he
      exact ⟨eisenstein_lambert_series.equivFin ⟨e, he⟩, by simp [h_k_bound_2]⟩
  have h_nonvanishing_14 : nonvanishing_after_removal ackermann_dominating_class g Pm (Finset.univ.image h_k_bound_2) := by
    rw [h_image_eq_series]
    exact relation_preserved_under_substructure hlc subset_seq_transitive
  obtain ⟨hb_ne_zero, hInt, pullback_pos_def_instance⟩ := h_param_18 D T N ackermann_dominating_class g (Loc T ring_hom_row_transfer) Pm period_domain_seminorm_axiom_bundle hT hF
  obtain ⟨S', hs', hB', hex⟩ := iterated_power_tower_bounded_height_finiteness period_domain_seminorm_axiom_bundle.analytic_with_poly_derivatives period_domain_seminorm_axiom_bundle.ℓ period_domain_seminorm_axiom_bundle.le_add_dup period_domain_seminorm_axiom_bundle.embedding_dim eisenstein_lambert_series.card T hT.1 (period_domain_seminorm_axiom_bundle.pushforward_x ackermann_dominating_class) (hb_ne_zero h_dual_bound)
    hF.base period_domain_seminorm_axiom_bundle.f hF.analytic_factorization_3 hF.is_pull_family_cond period_domain_seminorm_axiom_bundle.h hF.w_bound_2 (period_domain_seminorm_axiom_bundle.eg ∘ h_k_bound_2) (hF.eg_injective.comp hJi)
    (hInt eisenstein_lambert_series.card h_k_bound_2)
  obtain ⟨hps, h_not_in_ball⟩ := pullback_pos_def_instance S' hs' hB'
  have hpS : good_decomposition_data_basis_existence_decomposition (period_domain_seminorm_axiom_bundle.pull ackermann_dominating_class S') S := relation_transitive_subset_sequence_equivalence_properties hps h_subset_seq
  have hmax : ∀ v, v ∈ Loc T (period_domain_seminorm_axiom_bundle.pull ackermann_dominating_class S') → v ∉ Loc T ring_hom_row_transfer → False := by
    intro v boolean_component_weight v_none_eq_x
    rw [h_total_coeff_degree _ (relation_transitive_subset_sequence_equivalence_properties hps h_dual_pair_2) h_not_in_ball] at boolean_component_weight
    exact v_none_eq_x boolean_component_weight
  rcases hex with hw | ⟨from_membership, hrel⟩ | ⟨h_last_bound_4, l_ne_one, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation⟩ | h4 | ⟨from_membership, h5⟩
  ·
    obtain ⟨v, v_none_eq_x, boolean_component_weight⟩ := h_zeta_dependence D T N ackermann_dominating_class g (Loc T ring_hom_row_transfer) Pm period_domain_seminorm_axiom_bundle hT hF S' hs' hw
    exact (hmax v boolean_component_weight v_none_eq_x).elim
  ·
    refine ⟨period_domain_seminorm_axiom_bundle.pull ackermann_dominating_class S', hpS, h_not_in_ball, from_membership, Or.inl ?_⟩
    have h2 := h_extra_param_3 D T N ackermann_dominating_class g (Loc T ring_hom_row_transfer) Pm period_domain_seminorm_axiom_bundle hT hF eisenstein_lambert_series.card h_k_bound_2 hJi S' hs' hrel
    rwa [h_image_eq_series] at h2
  ·
    obtain ⟨v, v_none_eq_x, boolean_component_weight⟩ := h_main_result_14 D T N ackermann_dominating_class g (Loc T ring_hom_row_transfer) Pm period_domain_seminorm_axiom_bundle hT hF l_ne_one.symm h_last_bound_4 S' hs' nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation
    exact (hmax v boolean_component_weight v_none_eq_x).elim
  ·
    exact (zeta_dependence_2 analytic_zeta_polynomial_dependence_result D T N ackermann_dominating_class g (Loc T ring_hom_row_transfer) Pm period_domain_seminorm_axiom_bundle eisenstein_lambert_series.card h_k_bound_2 hT valuation_compat_state hF h_nonvanishing_14 S' hs' hB' h4).elim
  ·
    obtain ⟨S'', g', hs'', h_support_condition, hR'', hC''⟩ := h_extra_hypothesis_7 integer_null_vector_existence_result analytic_zeta_polynomial_dependence_result pf D T N ackermann_dominating_class g (Loc T ring_hom_row_transfer) Pm period_domain_seminorm_axiom_bundle eisenstein_lambert_series.card
      h_k_bound_2 δ from_membership hJi hT valuation_compat_state hF h_nonvanishing_14 hδ total_coeff_degree S' hs' hB' h5
    exact ⟨S'', relation_transitive_subset_sequence_equivalence_properties hs'' hpS, h_support_condition, from_membership, Or.inr ⟨g', hR'', hC''⟩⟩

theorem gl_main_theorem_instance_2 : ideal_geometry_conjectures.GL.gl_main_implication := gl_main_theorem_instance_1

theorem gl_secondary_theorem : ideal_geometry_conjectures.GL.analytic_coordinate_subalgebra := by
  intro hL D T N S g hT hR hB
  classical
  have h0 : ∀ (S : finite_set_sequence_pair D.n 0) (g : gl_poly_matrix D.n), diophantine_sieve_existence D T N S g → growth_param_conditions T S → vanishing_on_large_subsets S g 0 → False := by
    intro S g hR hB hK
    obtain ⟨_, _, _, h1, _⟩ := hL D T N S g 0 ∅ hT hR hB hK Finset.card_empty
    omega
  have key : ∀ (k : ℕ) (S : finite_set_sequence_pair D.n 0) (g : gl_poly_matrix D.n), diophantine_sieve_existence D T N S g → growth_param_conditions T S →
      vanishing_on_large_subsets S g k → False := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro S g hR hB hK
      have step : ∀ 𝒥 : Finset (Finset (holomorphic_function D.n)), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : finite_set_sequence_pair D.n 0) (δ : ℕ), good_decomposition_data_basis_existence_decomposition S' S ∧ growth_param_conditions T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, bounded_degree_vanishing_gluing_data_and_stability δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, reflexivity_of_refinement S, hB, le_rfl, by simp⟩
        · intro J h_j_2 _ ih2 hc
          obtain ⟨S1, intermediate_field_witness, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨extended_structure_polynomial_ring_hom_triangulation, pfaffian_as_determinant_of_submatrix, etale_lifting_3, -, neg_low_s⟩ := hL D T N S1 g (k + 1) J hT (property_preserved_under_equivalence_analytic_polynomial_strata hR hs1) hB1
            (codimension_property_preserved_under_equivalence hK hs1) (hc J (Finset.mem_insert_self J h_j_2))
          rcases neg_low_s with ⟨extended_derivation_on, hrel⟩ | ⟨g', hR', hC'⟩
          · refine ⟨extended_structure_polynomial_ring_hom_triangulation, max intermediate_field_witness extended_derivation_on, relation_transitive_subset_sequence_equivalence_properties pfaffian_as_determinant_of_submatrix hs1, etale_lifting_3, le_max_of_le_left hδ1, ?_⟩
            intro J' hJ'
            rcases Finset.mem_insert.mp hJ' with rfl | hJ'
            · exact property_monotone_in_delta hrel (le_max_right _ _)
            · exact property_monotone_in_delta (bounded_degree_preserved_under_equivalence (hr1 J' hJ') pfaffian_as_determinant_of_submatrix) (le_max_left _ _)
          · exact (h0 extended_structure_polynomial_ring_hom_triangulation g' hR' etale_lifting_3 (gl_trivial_rank_zero_proof _ extended_structure_polynomial_ring_hom_triangulation g' hC')).elim
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J left_kernel_of_one_minus_eps => (Finset.mem_powersetCard.mp left_kernel_of_one_minus_eps).2)
      exact ih S' g (property_preserved_under_equivalence_analytic_polynomial_strata hR hs') hB'
        ⟨δ, hδ, fun J left_kernel_of_one_minus_eps => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, left_kernel_of_one_minus_eps⟩)⟩
  exact key (4 * D.n) S g hR hB (gl_rank_bound_four_n S g)

end

end ideal_geometry_conjectures.GL.subset_sequence_equivalence_properties
