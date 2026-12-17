import Proofs.hahn_series_algebra_map
import Proofs.cell_complex_implication_chain

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cell_complex_analytic_continuation

open integral_covering_and_lifting.germ_structure_main_theorem
open integral_covering_and_lifting.germ_structure_main_theorem Set Cone integral_covering_and_lifting
open scoped LaurentSeries

namespace main_result_210

theorem nat_is_unit_in_valuation_subring {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O) := by
  have hmem : (n : K)⁻¹ ∈ O := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem nat_is_unit_in_valuation_subring_subring {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O.toSubring) := by
  have hmem : (n : K)⁻¹ ∈ O.toSubring := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem poly_map_coeff_commutes {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (D : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R')
    (j : ℕ) (w : ℤ) : (D.map ρ).c j w = ρ (D.c j w) := by
  simp [step_function_structure_matrix_step_filtration_foundations.c, step_function_structure_matrix_step_filtration_foundations.map, HahnSeries.map_coeff]

theorem map_coeff_composition {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (D : extended_curve_data R g n)
    (ρ : R →+* R') (p : index_type_resolution_approximation_system n) : (D.map ρ).indicator_map p = ρ (D.indicator_map p) := by
  rcases p with p | p
  · exact poly_map_coeff_commutes D.tostep_function_structure_matrix_step_filtration_foundations ρ p.1 p.2
  · rfl

theorem inverse_series_map_injective {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (hρ : Function.Injective ρ) (p : ℕ → R) (y : R⸨X⸩) :
    gen_element_of_index_schanuel_main_existence (ρ ∘ p) (y.map ρ) = ρ (gen_element_of_index_schanuel_main_existence p y) := by
  unfold gen_element_of_index_schanuel_main_existence
  have e : (fun l : ℕ => (y.map ρ).coeff (-(l : ℤ)) * (ρ ∘ p) l) =
      fun l : ℕ => ρ (y.coeff (-(l : ℤ)) * p l) := by
    funext l
    simp [HahnSeries.map_coeff]
  rw [e]
  by_cases hf : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite
  · exact (map_finsum ρ hf).symm
  · have hs : (Function.support fun l : ℕ => ρ (y.coeff (-(l : ℤ)) * p l)) =
        Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l := by
      ext l
      simp only [Function.mem_support, ne_eq]
      exact not_congr (map_eq_zero_iff ρ hρ)
    rw [finsum_of_infinite_support hf, finsum_of_infinite_support (hs ▸ hf), map_zero]

theorem derivation_transfer (cells : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound) {K : Type} [Field K] [CharZero K]
    (O : ValuationSubring K) (hq : ∀ c : ℚ, (c : K) ∈ O) {g : ℕ} (hg : 0 < g)
    (D : step_function_structure_matrix_step_filtration_foundations K g) (frame_derivative_formula : D.good_hypotheses) (hn : D.sub_equiv_mapped_inductive)
    (height_product_bound_height_invariance_and_dependence : ∀ p ∈ integral_covering_and_lifting.full_index_range g, D.c p.1 p.2 ∈ O) :
    ∃ D₀ : step_function_structure_matrix_step_filtration_foundations O g, D₀.good_hypotheses ∧ D₀.sub_equiv_mapped_inductive ∧ D₀.map O.subtype = D := by
  have cubic_diophantine_bound_for_helper_fn := (cells.height_with_iff.generate K O.toSubring g D hg
    (nat_is_unit_in_valuation_subring_subring O hq _ (Nat.factorial_ne_zero _)) frame_derivative_formula).2 hn height_product_bound_height_invariance_and_dependence
  obtain ⟨D₀, h1, h2, h3, -⟩ :=
    (cells.height_with_iff.ring_span_char K g D frame_derivative_formula).2.2.2.2.2.2 O O.subtype O.subtype_injective
    (fun j w => ⟨⟨_, cubic_diophantine_bound_for_helper_fn j w⟩, rfl⟩)
  exact ⟨D₀, h1, h3 hn, h2⟩

end main_result_210

theorem main_result_210 : cell_complex_hypotheses_imply_opaque_prop_f := by
  intro stalk_ring_hom_compatibility g n S₀ Q co cell hg hD K _ _ r M M' group_convolution_form existence_special_eigenvector group_action_jet_smoothness O ev pos_log_bound cone_satisfaction
  obtain ⟨z, hz, h_xj_in_o, l, hl⟩ := cone_satisfaction
  obtain ⟨b, D, h_solution_exists, co_intertwining⟩ := (hD.triple_from_pair K M group_convolution_form z).1 hz
  obtain ⟨⟨⟨-, -, obtain_component_7, -⟩, h_clearable_product, -⟩, h_etale_chart_2, Φ, hΦ, -⟩ := h_solution_exists
  have hq : ∀ c : ℚ, (c : K) ∈ O := pos_log_bound.2.1
  have h_p_divides : ∀ p ∈ full_index_range g n, D.indicator_map p ∈ O := by
    intro p hp
    have hp' : p ∈ Set.range co := by rw [hD.box.1]; exact hp
    obtain ⟨q, rfl⟩ := hp'
    have h := h_xj_in_o q
    rw [← co_intertwining] at h
    exact h
  have height_product_bound_height_invariance_and_dependence : ∀ p ∈ integral_covering_and_lifting.full_index_range g, D.c p.1 p.2 ∈ O := fun p hp =>
    h_p_divides (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
  obtain ⟨D₀, cons_le_sum_pairs, quadratic_form_real_part_nonnegativity, is_unit_preserved_under_ring_map⟩ :=
    main_result_210.derivation_transfer stalk_ring_hom_compatibility.cells O hq hg D.tostep_function_structure_matrix_step_filtration_foundations h_etale_chart_2.1 h_clearable_product height_product_bound_height_invariance_and_dependence
  have cubic_diophantine_bound_for_helper_fn : ∀ j w, D.c j w ∈ O := by
    intro j w
    rw [← is_unit_preserved_under_ring_map, main_result_210.poly_map_coeff_commutes]
    exact (D₀.c j w).2
  have complex_sign_to_zmod2 : ∀ i j, D.val i j ∈ O := by
    intro i j
    have intertwining_structured_decomposition_partition_3 := stalk_ring_hom_compatibility.embedding_structure_valuation_independence_properties K g D.tostep_function_structure_matrix_step_filtration_foundations h_etale_chart_2.1
    refine (intertwining_structured_decomposition_partition_3.2 (D.val i) (h_etale_chart_2.2 i)).2.2.2.1 O.toSubring cubic_diophantine_bound_for_helper_fn ?_ j
    intro j' hj'
    exact h_p_divides (Sum.inr (i, j')) (Finset.inr_mem_disjSum.2 (Finset.mem_product.2
      ⟨Finset.mem_univ _, Finset.mem_Icc.2 hj'⟩))
  obtain ⟨complex_invariance, h_invariance_2⟩ := D
  simp only at is_unit_preserved_under_ring_map complex_sign_to_zmod2 obtain_component_7 h_clearable_product h_etale_chart_2 co_intertwining hΦ h_p_divides
  subst is_unit_preserved_under_ring_map
  let D₁ : extended_curve_data O g n := ⟨D₀, fun i j => ⟨h_invariance_2 i j, complex_sign_to_zmod2 i j⟩⟩
  have hD1 : D₁.map O.subtype = ⟨D₀.map O.subtype, h_invariance_2⟩ := rfl
  have frame_height_bound : ∀ i, is_cone_point D₀ (D₁.val i) := by
    intro i
    obtain ⟨h0, sieve_nonzero_cond, hmul⟩ := h_etale_chart_2.2 i
    refine ⟨Subtype.ext h0, fun j hj => Subtype.ext (sieve_nonzero_cond j hj), fun a b => ?_⟩
    apply O.subtype_injective
    have e := main_result_210.inverse_series_map_injective O.subtype O.subtype_injective (D₁.val i)
      (D₀.f a * D₀.f b)
    have hm : (D₀.f a * D₀.f b).map O.subtype =
        (D₀.map O.subtype).f a * (D₀.map O.subtype).f b := by
      exact HahnSeries.map_mul (O.subtype.toNonUnitalRingHom) (x := D₀.f a) (y := D₀.f b)
    rw [hm] at e
    rw [← e, map_mul]
    exact hmul a b
  have hv1 : D₁.good_hypotheses := ⟨cons_le_sum_pairs, frame_height_bound⟩
  refine ⟨D₁, Φ, hv1, quadratic_form_real_part_nonnegativity, hΦ, ?_⟩
  have hdisc := hD.discr O D₁ z.1
    (main_result_210.nat_is_unit_in_valuation_subring O hq _ (Nat.factorial_ne_zero _)) hv1 quadratic_form_real_part_nonnegativity obtain_component_7
  apply (hdisc ℂ ev).1
  refine ⟨l, ?_⟩
  have hcoe : ((MvPolynomial.aeval (D₁.indicator_map ∘ co) (Q.δ z.1 l) : O) : K) =
      MvPolynomial.aeval z.2 (Q.δ z.1 l) := by
    have h := MvPolynomial.comp_aeval_apply (D₁.indicator_map ∘ co) O.subtype.toIntAlgHom (Q.δ z.1 l)
    have e : (fun i => O.subtype.toIntAlgHom ((D₁.indicator_map ∘ co) i)) =
        (D₁.map O.subtype).indicator_map ∘ co := by
      funext i
      simp [main_result_210.map_coeff_composition]
    rw [e, hD1, co_intertwining] at h
    rw [← h]
    rfl
  have hunit : IsUnit (MvPolynomial.aeval (D₁.indicator_map ∘ co) (Q.δ z.1 l) : O) :=
    (O.valuation_eq_one_iff _).2 (by rw [hcoe]; exact hl)
  exact (hunit.map ev).ne_zero

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cell_complex_analytic_continuation
