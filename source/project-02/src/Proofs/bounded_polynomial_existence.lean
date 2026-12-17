module
public import Proofs.valuation_subring_finite_place
public import Proofs.global_polynomial_existence
public import Proofs.admissible_family
public import Proofs.reduction_data_valuation
public import Proofs.cross_ratio_discriminant_identity
public import Proofs.trace_frame_map_poly

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d : ℕ} {Ω : Type}

theorem reduced_family_structure.existence_of_bounded_polynomial (V : reduced_family_structure hT s d Ω) {b : coefficient_data s V.admissible_family_coefficient_space}
    (hb : ∀ o, (V.C o).ring_aut_extension_structure (V.f o) (b.pair_data_map (V.gen_element_of_index_schanuel_main_existence o))) (A B : s.σ.Γ)
    (hAB : ∀ o, ∃ l ∉ (V.X o).S, (V.C o).pair l = (A, B)) :
    ∃ P : pair_data_linear_recurrence_and_polynomial_bounds V.admissible_family_coefficient_space, ∀ o, (P.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)).validity_conditions_ring_homomorphism_compatibility (b.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)) A B s.four_sigma_squared ∧
      ∀ l ∉ (V.X o).S, (V.C o).pair l = (A, B) → FinitePlace.mk l (V.gen_element_of_index_schanuel_main_existence o b.U) ≤ 1 →
        ∀ z ∈ (P.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)).curry_at_pair (b.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)) A s.four_sigma_squared, FinitePlace.mk l z ≤ 1 := by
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
  refine ⟨P, fun o => ⟨global_covering_structure.structure_main_properties.cone_membership_from_bound (hP o) (hb o) (key o).1, fun l hl hp hU z hz => ?_⟩⟩
  have hf : ∀ i, V.f o i ∈ (V.X o).kahler_span l hl i.1.1 := fun i => by
    rw [← (V.C o).coordinate_evaluation_identity (V.admissible o) hl hT]
    exact frame_indexing_data.mem_spectrum_iff_forall_levels.1 ((V.reduced o i.1).mem i.2) l
  have hcan : (V.C o).structure_main_properties ((V.C o).pair l).1 ((V.C o).pair l).2 (P.pair_data_map (V.gen_element_of_index_schanuel_main_existence o)) := by
    rw [hp]
    exact hP o
  have hle := global_covering_structure.structure_main_properties.entry_le_one (V.admissible o) hl hcan (hb o) hf hU
  rw [hp] at hle
  exact hle z hz

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
