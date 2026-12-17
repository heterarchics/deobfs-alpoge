module
public import Proofs.bounded_poly_approximation_mono
public import Proofs.bounded_model_cocycle
public import Proofs.trivial_size_measure
public import Proofs.iterate_bound_computability
public import Proofs.bounded_polynomial_existence
public import Proofs.fiber_size_iterated_bound
public import Proofs.poly_resultant_factorization

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {G : ℕ → ℕ} {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d b : ℕ} {Ω : Type}

private theorem iterated_bound_le_sixth_iterate (hG : good_function_structure_probabilistic_independence_bounds G) {x k : ℕ} (hk : k ≤ 5) (hx : x ≤ iterated_99_composition^[k] G ((iterated_99_composition^[5] G)^[1] b)) :
    x ≤ iterated_99_composition^[6] G b :=
  hG.bounded_composite_iterate_bound (by norm_num) (hG.iterate_composition_bound_fast_growing_iterate_bounds_3 hk hx)

private theorem univariate_coefficient_size_bound {R : Type} [CommRing R] (ν : subadditive_monotone_functional R) (hG : good_function_structure_probabilistic_independence_bounds G) {k : ℕ} (hk : k ≤ 5) {q : R[X]}
    (hq : ν.product_ball.size q ≤ iterated_99_composition^[k] G ((iterated_99_composition^[5] G)^[1] b)) : ∀ z ∈ coeff_range q, ν.size z ≤ iterated_99_composition^[6] G b := by
  rintro _ ⟨i, rfl⟩
  exact hG.bounded_composite_iterate_bound (by norm_num) (ν.coeff_bound_via_house (hG.iterate_pair_distinct 5) (hG.iterate_composition_bound_fast_growing_iterate_bounds_3 hk hq) i)

private theorem bivariate_coefficient_size_bound {R : Type} [CommRing R] (ν : subadditive_monotone_functional R) (hG : good_function_structure_probabilistic_independence_bounds G) {k : ℕ} (hk : k ≤ 5)
    {q : R[X][Y]} (hq : ν.half_module.size q ≤ iterated_99_composition^[k] G ((iterated_99_composition^[5] G)^[1] b)) :
    ∀ z ∈ bivariate_coeff_range q, ν.size z ≤ iterated_99_composition^[6] G b := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact hG.bounded_composite_iterate_bound (by norm_num)
    (ν.coeff_bound_via_house (hG.iterate_pair_distinct 5) (ν.product_ball.coeff_bound_via_house (hG.iterate_pair_distinct 5) (hG.iterate_composition_bound_fast_growing_iterate_bounds_3 hk hq) j) i)

theorem reduced_family_structure.model_bounded.existence_of_bounded_polynomial (hG : good_function_structure_probabilistic_independence_bounds G) (hs : s.model_bounded b) (hd : d ≤ b)
    {V : reduced_family_structure hT s d Ω} (hV : V.model_bounded b) {t : coefficient_data s V.admissible_family_coefficient_space}
    (ht : ∀ o, (V.C o).ring_aut_extension_structure (V.f o) (t.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)))
    (hU : ∀ o, (make_size_from_height_scaled (V.X o).F (V.J o)).size (V.gen_element_of_index_schanuel_main_existence o t.U) ≤ b) (A B : s.σ.Γ)
    (hAB : ∀ o, ∃ l ∉ (V.X o).S, (V.C o).pair l = (A, B)) :
    ∃ P : pair_data_linear_recurrence_and_polynomial_bounds V.admissible_family_coefficient_space, ∀ o, (P.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)).validity_conditions_ring_homomorphism_compatibility (t.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)) A B s.four_sigma_squared ∧
      (∀ l ∉ (V.X o).S, (V.C o).pair l = (A, B) → FinitePlace.mk l (V.gen_element_of_index_schanuel_main_existence o t.U) ≤ 1 →
        ∀ z ∈ (P.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)).curry_at_pair (t.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)) A s.four_sigma_squared, FinitePlace.mk l z ≤ 1) ∧
      (P.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)).model_bounded (trivial_size_measure _) (iterated_99_composition^[6] G b) ∧
      ∀ z ∈ (P.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)).curry_at_pair (t.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)) A s.four_sigma_squared,
        (make_size_from_height_scaled (V.X o).F (V.J o)).size z ≤ iterated_99_composition^[6] G b := by
  have key : ∀ o, coeff_one_and_degree_le (s.σ.degree_param_map_ring_hom_group * s.σ.degree_param_map_ring_hom_group) ((V.C o).abbrev_scaled_polynomial A B) ∧
      IsCoprime ((V.C o).abbrev_scaled_polynomial A B) ((V.C o).affine_ratio_map A) := by
    intro o
    obtain ⟨l, hl, hp⟩ := hAB o
    have h := (V.C o).pair_property_holds_perturbed_var_map_bounds (V.admissible o) hl
    rw [hp] at h
    obtain ⟨m, n, -, hmn, hm, hn⟩ := h.coprime
    refine ⟨h.monic, ?_⟩
    rw [← Polynomial.isCoprime_map (algebraMap (V.X o).F (V.X o).convex_closure), ← hm, ← hn]
    obtain ⟨u, v, huv⟩ := hmn
    exact ⟨u.map _, v.map _, by rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, huv,
      Polynomial.map_one]⟩
  obtain ⟨P, hP⟩ := V.main_existence_result_linear_recurrence_and_polynomial_bounds A B (fun o => (key o).1) (fun o => (key o).2)
  obtain ⟨w, hw, h_wd_eq⟩ := bounded_subring_linear_recurrence_and_polynomial_bounds.exists_low_degree_factor P.n fun o => (hP o).nonzero.map_ne_zero_2
  let P' : pair_data_linear_recurrence_and_polynomial_bounds V.admissible_family_coefficient_space := { P with term_hdrcwx := w, degree_bound_3 := P.n.natDegree }
  have hcan : ∀ o, (V.C o).structure_main_properties A B (P'.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)) := fun o =>
    ⟨(hP o).num, (hP o).den, (hP o).n_eq, hw.map _, (hP o).polar, (hP o).eqn, (hP o).lcInv, (hP o).wronskian,
      (hP o).degree_lt, (hP o).bezout_identity_polynomial⟩
  have hb : b ≤ (iterated_99_composition^[5] G)^[1] b := (hG.iterate_pair_distinct 5).le_iterate_self 1 b
  have hs' : s.model_bounded ((iterated_99_composition^[5] G)^[1] b) := hs.mono hb
  have h_j_bound_5 : ∀ o, (V.C o).bounded_approximation_structure (V.J o) ((iterated_99_composition^[5] G)^[1] b) := fun o => by
    rw [Function.iterate_one]
    exact admissible_family_structure.model_bounded.main_approximation_bound_linear_recurrence_and_polynomial_bounds hG hs hd hV.model_bounded_2 o
  have hn : ∀ o, (make_size_from_height_scaled (V.X o).F (V.J o)).product_ball.size (P'.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)).n ≤ iterated_99_composition^[6] G b := fun o =>
    iterated_bound_le_sixth_iterate hG (k := 1) (by norm_num) (global_covering_structure.bounded_approximation_structure.n_size_bound hG hs' (h_j_bound_5 o) (hcan o))
  have hnd : P.n.natDegree ≤ iterated_99_composition^[6] G b := bounded_subring_linear_recurrence_and_polynomial_bounds.ring_homomorphism_family_jointly_injective.natDegree_bounded_by_family fun o =>
    ((make_size_from_height_scaled (V.X o).F (V.J o)).natDegree_le_height _).trans (hn o)
  refine ⟨P', fun o => ⟨global_covering_structure.structure_main_properties.cone_membership_from_bound (hcan o) (ht o) (key o).1, fun l hl hp hU' z hz => ?_,
    ?_, fun z hz => ?_⟩⟩
  · have hf : ∀ i, V.f o i ∈ (V.X o).kahler_span l hl i.1.1 := fun i => by
      rw [← (V.C o).coordinate_evaluation_identity (V.admissible o) hl hT]
      exact frame_indexing_data.mem_spectrum_iff_forall_levels.1 ((V.reduced o i.1).mem i.2) l
    have hc : (V.C o).structure_main_properties ((V.C o).pair l).1 ((V.C o).pair l).2 (P'.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)) := by
      rw [hp]
      exact hcan o
    have hle := global_covering_structure.structure_main_properties.entry_le_one (V.admissible o) hl hc (ht o) hf hU'
    rw [hp] at hle
    exact hle z hz
  · set ν := make_size_from_height_scaled (V.X o).F (V.J o)
    refine ⟨(bivariate_poly_size_trivial_le_nu ν _).trans
        (iterated_bound_le_sixth_iterate hG (by norm_num) (global_covering_structure.bounded_approximation_structure.numerator_size_bound hG (h_j_bound_5 o) (hcan o))),
      (bivariate_poly_size_trivial_le_nu ν _).trans
        (iterated_bound_le_sixth_iterate hG (by norm_num) (global_covering_structure.bounded_approximation_structure.denominator_size_bound hG (h_j_bound_5 o) (hcan o))),
      (bivariate_poly_size_trivial_le_nu ν _).trans
        (iterated_bound_le_sixth_iterate hG (by norm_num) (global_covering_structure.bounded_approximation_structure.size_bound_perturbed_var_map_bounds hG hs' (h_j_bound_5 o) (hcan o))),
      (bivariate_poly_size_trivial_le_nu ν _).trans
        (iterated_bound_le_sixth_iterate hG (by norm_num) (global_covering_structure.bounded_approximation_structure.size_bound_fiber_power hG hs' (h_j_bound_5 o) (hcan o))),
      (poly_size_trivial_le_nu ν _).trans (hn o), ?_, hnd,
      (poly_size_trivial_le_nu ν _).trans
        (iterated_bound_le_sixth_iterate hG (by norm_num) (global_covering_structure.bounded_approximation_structure.size_bound_monic_fiber hG hs' (h_j_bound_5 o) (hcan o) (key o).1.pad_with_N)),
      (bivariate_poly_size_trivial_le_nu ν _).trans
        (iterated_bound_le_sixth_iterate hG (by norm_num) (global_covering_structure.bounded_approximation_structure.chi_size_bound hG hs' (h_j_bound_5 o) (hcan o))),
      trivial_size_le_n _⟩
    rw [trivial_poly_size_eq_natDegree]
    exact natDegree_map_le.trans (h_wd_eq.trans hnd)
  · set ν := make_size_from_height_scaled (V.X o).F (V.J o)
    simp only [pair_data_linear_recurrence_and_polynomial_bounds.curry_at_pair, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
    rcases hz with rfl | ((((((((hz | hz) | hz) | hz) | hz) | hz) | hz) | hz) | ⟨i, hz⟩)
    · exact hG.base_bound_implies_iterate_bound 6 (hU o)
    · rw [(ht o).eqn_poly A] at hz
      exact bivariate_coefficient_size_bound ν hG (k := 0) (by norm_num) (hG.base_bound_implies_iterate_bound 0 ((h_j_bound_5 o).eqn_poly A)) z hz
    · exact bivariate_coefficient_size_bound ν hG (by norm_num) (global_covering_structure.bounded_approximation_structure.numerator_size_bound hG (h_j_bound_5 o) (hcan o)) z hz
    · exact bivariate_coefficient_size_bound ν hG (by norm_num) (global_covering_structure.bounded_approximation_structure.denominator_size_bound hG (h_j_bound_5 o) (hcan o)) z hz
    · exact bivariate_coefficient_size_bound ν hG (by norm_num)
        (global_covering_structure.bounded_approximation_structure.size_bound_perturbed_var_map_bounds hG hs' (h_j_bound_5 o) (hcan o)) z hz
    · exact bivariate_coefficient_size_bound ν hG (by norm_num)
        (global_covering_structure.bounded_approximation_structure.size_bound_fiber_power hG hs' (h_j_bound_5 o) (hcan o)) z hz
    · exact univariate_coefficient_size_bound ν hG (k := 1) (by norm_num) (global_covering_structure.bounded_approximation_structure.n_size_bound hG hs' (h_j_bound_5 o) (hcan o)) z hz
    · exact univariate_coefficient_size_bound ν hG (by norm_num)
        (global_covering_structure.bounded_approximation_structure.size_bound_monic_fiber hG hs' (h_j_bound_5 o) (hcan o) (key o).1.pad_with_N) z hz
    · exact univariate_coefficient_size_bound ν hG (by norm_num)
        (global_covering_structure.bounded_approximation_structure.power_size_bound_perturbed_var_map_bounds hG hs' (h_j_bound_5 o) (hcan o)) z hz
    · exact bivariate_coefficient_size_bound ν hG (by norm_num) (global_covering_structure.bounded_approximation_structure.size_bound_for_remainder_modulo hG hs' (h_j_bound_5 o) (ht o)
        (fun a => (hV.basis o a).mono hb) A i) z hz

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
