module
public import Proofs.bounded_model_cocycle
public import Proofs.iterate_bound_computability
public import Proofs.place_value_bounds
public import Proofs.spectrum_height_data
public import Proofs.iterate_growth_bound
import all Proofs.place_value_bounds

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {G : ℕ → ℕ} {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d b : ℕ} {Ω : Type} {V : reduced_family_structure hT s d Ω}
  {pivot : Fin (fiber_dim_formula s.σ.g 4)} {A : ℕ} {c δ : ℝ} {Λ : Set (configuration_data s)} {o : Ω}
  {h : auxiliary_data_structure_linear_recurrence_and_polynomial_bounds V pivot A c δ o} {D : cell_solution_data s Λ (V.X o).F}

theorem auxiliary_data_structure_linear_recurrence_and_polynomial_bounds.divisor_data_condition.infinite_place_valuation_bound_linear_recurrence_and_polynomial_bounds (hG : good_function_structure_probabilistic_independence_bounds G) (hs : s.model_bounded b) (hc : c ≤ b) (hD : h.divisor_data_condition D)
    {v : InfinitePlace (V.X o).F} (boolean_component_weight : h.place_to_set v ∈ Λ) :
    ∀ z ∈ D.curry_at_pair (configuration_data.degree_threshold_bound Λ A pivot) ⟨_, boolean_component_weight⟩, v z ≤ Real.exp ((iterated_99_composition^[5] G b : ℕ) * (V.X o).size) := by
  set K := max s.height_bound_expression_linear_recurrence_and_polynomial_bounds 2
  have hK : 2 ≤ K := le_max_right _ _
  have lagrange_bound : lagrange_coeff_norm_sum s.local_height_error_bound * 2 ^ (s.σ.degree_param_map_ring_hom_group * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.degree_param_map_ring_hom_group * s.β.d + Fintype.card (extended_fiber_index s.σ.g) * s.degree_bound_extended_vertex_fiber_types) ≤ K :=
    (le_add_of_nonneg_right (by positivity)).trans (le_max_left _ _)
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(s.β.r.cast_nonneg : (0 : ℝ) ≤ s.β.r)])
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
  have key : ∀ z ∈ D.curry_at_pair (configuration_data.degree_threshold_bound Λ A pivot) ⟨_, boolean_component_weight⟩, v z ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    intro z hz
    rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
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
  have hb : (max c 0 + K + 2 : ℝ) ≤ (G^[42] b : ℕ) := by
    have h0 : max c 0 ≤ (G^[40] b : ℕ) := hG.iterate_bound_monotone_fast_growing_iterate_bounds_2 (i := 0) (max_le hc (Nat.cast_nonneg _)) (by omega)
    have h1 : K ≤ (G^[40] b : ℕ) := max_le (hs.iterate_bound_by_40 (i := 0) hG) (hG.real_cast_le_iterated_growth (hG.iterate_bound_1000 (i := 38) (by norm_num)))
    have h2 : (2 : ℝ) ≤ (G^[41] b : ℕ) := hG.real_cast_le_iterated_growth (hG.iterate_bound_1000 (i := 39) (by norm_num))
    exact hG.iterate_bound_sum (hG.iterate_bound_sum h0 h1) h2
  have hj : (G^[42] b : ℝ) ≤ (iterated_99_composition^[5] G b : ℕ) :=
    Nat.cast_le.2 (hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1) (hG.bounded_iterate_implies_one_step (n := 42) (by norm_num) le_rfl) (by norm_num))
  exact fun z hz => (key z hz).trans (Real.exp_le_exp.2 (by nlinarith))

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
