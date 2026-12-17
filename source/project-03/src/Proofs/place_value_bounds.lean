module
public import Proofs.line_configuration_matrix

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d : ℕ} {Ω : Type} {V : reduced_family_structure hT s d Ω} {pivot : Fin (fiber_dim_formula s.σ.g 4)} {A : ℕ} {c δ : ℝ}
  {Λ : Set (configuration_data s)}

private theorem inverse_natural_number_place_bound {F : Type} [Field F] [NumberField F] (v : InfinitePlace F) {q : ℕ}
    (hq : 0 < q) : v ((q : F)⁻¹) ≤ 1 := by
  have boolean_component_weight : v (q : F) = q := by
    rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
  rw [map_inv₀, boolean_component_weight]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hq)

theorem auxiliary_data_structure_linear_recurrence_and_polynomial_bounds.divisor_data_condition.fiber_finite_v2 {o : Ω} {h : auxiliary_data_structure_linear_recurrence_and_polynomial_bounds V pivot A c δ o} {D : cell_solution_data s Λ (V.X o).F}
    (hD : h.divisor_data_condition D) {l : HeightOneSpectrum (𝓞 (V.X o).F)} (hl : h.spectrum_to_set l ∈ Λ) :
    (∀ z ∈ D.curry_at_pair (configuration_data.degree_threshold_bound Λ A pivot) ⟨_, hl⟩, FinitePlace.mk l z ≤ 1) ∧
      D.summand_weight (configuration_data.degree_threshold_bound Λ A pivot) ⟨_, hl⟩ = (h.U : (V.X o).F)⁻¹ := by
  have hfin := h.finite_place_cond l
  have he : (h.spectrum_to_set l).sym2_nat_abs_sq = 0 := by simp [configuration_data.sym2_nat_abs_sq, hfin.finite]
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
    · rcases Set.mem_insert_iff.1 hz with rfl | hz
      · show FinitePlace.mk l (D.base.computable_inv_computable_function_closure_2 ^ (h.spectrum_to_set l).sym2_nat_abs_sq) ≤ 1
        rw [he, pow_zero, map_one]
      · obtain ⟨η, hη, hz⟩ := Set.mem_iUnion₂.1 hz
        exact (hD.table _ η).entry_le_one (fun c => hfin.mem η hη c) z hz
    · rw [hD.θ]
      show FinitePlace.mk l (if (h.spectrum_to_set l).infinite then _ else 1) ≤ 1
      rw [hfin.finite]
      exact (map_one _).le
    · obtain ⟨N, hN, h_witness_33⟩ := hfin.inverse
      rw [hD.M ⟨_, hl⟩ N hN j, finite_place_mk_le_one_iff_valuation_le_one]
      show l.valuation _ (h.U * (h.q : (V.X o).F) ^ (8 * (h.spectrum_to_set l).sym2_nat_abs_sq) * _ * N pivot j) ≤ 1
      rw [he, mul_zero, pow_zero, mul_one]
      exact h_witness_33 j
  · show D.base.h_coefficient_2 * D.base.computable_inv_computable_function_closure_2 ^ (h.spectrum_to_set l).sym2_nat_abs_sq = _
    rw [he, pow_zero, mul_one, hD.h_coefficient_2]

theorem auxiliary_data_structure_linear_recurrence_and_polynomial_bounds.infinite_place_exp_bound_linear_recurrence_and_polynomial_bounds (s : graph_data_with_weight_condition) (c : ℝ) : ∃ c' : ℝ, 0 < c' ∧
    ∀ {hT : combined_properties_bundle_structure} {d : ℕ} {Ω : Type} {V : reduced_family_structure hT s d Ω} {pivot : Fin (fiber_dim_formula s.σ.g 4)} {A : ℕ}
      {δ : ℝ} {Λ : Set (configuration_data s)} {o : Ω} {h : auxiliary_data_structure_linear_recurrence_and_polynomial_bounds V pivot A c δ o} {D : cell_solution_data s Λ (V.X o).F},
      h.divisor_data_condition D → ∀ {v : InfinitePlace (V.X o).F} (boolean_component_weight : h.place_to_set v ∈ Λ),
        (∀ z ∈ D.curry_at_pair (configuration_data.degree_threshold_bound Λ A pivot) ⟨_, boolean_component_weight⟩, v z ≤ Real.exp (c' * (V.X o).size)) ∧
          D.summand_weight (configuration_data.degree_threshold_bound Λ A pivot) ⟨_, boolean_component_weight⟩ = ((((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ) : (V.X o).F) := by
  obtain ⟨K, hK, lagrange_bound⟩ : ∃ K : ℝ, 2 ≤ K ∧ lagrange_coeff_norm_sum s.local_height_error_bound * 2 ^ (s.σ.degree_param_map_ring_hom_group * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.degree_param_map_ring_hom_group * s.β.d + Fintype.card (extended_fiber_index s.σ.g) * s.degree_bound_extended_vertex_fiber_types) ≤ K :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(s.β.r.cast_nonneg : (0 : ℝ) ≤ s.β.r)])
  refine ⟨max c 0 + K + 2, by linarith [le_max_right c 0], ?_⟩
  intro hT d Ω V pivot A δ Λ o h D hD v boolean_component_weight
  have hinf := h.infinite_place_cond v
  have he : (h.place_to_set v).sym2_nat_abs_sq = 1 := by simp [configuration_data.sym2_nat_abs_sq, hinf.infinite]
  have log_height_upper_bound_height_bounds_and_monotonicity := (V.X o).size_L_at_least_one
  have k_exp_bound : K ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    have h1 : max c 0 + K + 2 ≤ (max c 0 + K + 2) * (V.X o).size :=
      le_mul_of_one_le_right (by linarith [le_max_right c 0]) log_height_upper_bound_height_bounds_and_monotonicity
    have h2 := Real.add_one_le_exp ((max c 0 + K + 2) * (V.X o).size)
    linarith [le_max_right c 0]
  have exp_size_bound : Real.exp (c * (V.X o).size) ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    gcongr
    linarith [le_max_left c 0, le_max_right c 0]
  have hf : ∀ i, V.f o i ∈ (V.X o).core_K_indexed i.1.1 := fun i =>
    (V.reduced o i.1).span_eq ▸ Submodule.subset_span ⟨i.2, rfl⟩
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
    · rcases Set.mem_insert_iff.1 hz with rfl | hz
      · show v (D.base.computable_inv_computable_function_closure_2 ^ (h.place_to_set v).sym2_nat_abs_sq) ≤ _
        rw [he, pow_one, hD.computable_inv_computable_function_closure_2]
        linarith [inverse_natural_number_place_bound v h.q_pos]
      · obtain ⟨η, hη, hz⟩ := Set.mem_iUnion₂.1 hz
        have hz' := (hD.table ⟨_, boolean_component_weight⟩ η).infinite_place_bound_from_frame (B := s.local_height_error_bound)
          (D := (8 * s.σ.degree_param_map_ring_hom_group + 2) * s.auxiliary_degree_sq_plus_r)
          (fun c => ((V.C o).combined_filtration_bound hf η c).smul _) ((V.C o).le_sigma_times_beta_d η)
          s.parameter_size_inequalities.2.2 le_rfl hM (fun c => hinf.norm_le η hη c) z hz
        linarith
    · rw [hD.θ]
      show v (if (h.place_to_set v).infinite then _ else 1) ≤ _
      simp only [hinf.infinite, ↓reduceIte]
      linarith [h.z24_over_m12D2k_bound v a]
    · obtain ⟨N, hN, h_witness_33⟩ := hinf.inverse
      rw [hD.M ⟨_, boolean_component_weight⟩ N hN j]
      show v (h.U * (h.q : (V.X o).F) ^ (8 * (h.place_to_set v).sym2_nat_abs_sq) * _ * N pivot j) ≤ _
      rw [he, mul_one]
      exact (h_witness_33 j).trans exp_size_bound
  · show D.base.h_coefficient_2 * D.base.computable_inv_computable_function_closure_2 ^ (h.place_to_set v).sym2_nat_abs_sq = _
    rw [he, pow_one, hD.h_coefficient_2, hD.computable_inv_computable_function_closure_2]
    push_cast
    rw [mul_inv]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
