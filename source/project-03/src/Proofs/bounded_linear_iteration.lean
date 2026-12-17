module
public import Proofs.bounded_poly_approximation_mono
public import Proofs.bounded_model_cocycle
public import Proofs.bounded_data_structures
public import Proofs.iterate_bound_computability
public import Proofs.table_frame_compatibility
public import Proofs.iterate_approximation_relation
public import Proofs.line_bundle_size_bounds
public import Proofs.bounded_polynomial_approximation

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {G : ℕ → ℕ} {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d b : ℕ} {Ω : Type}

theorem reduced_family_structure.model_bounded.pivot_count_bound (hG : good_function_structure_probabilistic_independence_bounds G) (hs : s.model_bounded b) (hd : d ≤ b) {V : reduced_family_structure hT s d Ω}
    (hV : V.model_bounded b) (o : Ω) (η : s.extended_vertex_type) {sc : extended_fiber_index s.σ.g → (V.X o).F}
    (eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ c, (make_size_from_height_scaled (V.X o).F (V.J o)).size (sc c) ≤ b)
    {t : hilbert_iancu_auxiliary_data (extended_fiber_index s.σ.g) s.degree_bound_extended_vertex_fiber_types (V.X o).F}
    (ht : t.table_frame_compatibility ((V.C o).build_frame η) fun c => sc c • (V.C o).scalar_family_evaluation (V.f o) η c) :
    t.model_bounded (make_size_from_height_scaled (V.X o).F (V.J o)) (iterated_99_composition^[6] G b) := by
  have hH : good_function_structure_probabilistic_independence_bounds (iterated_99_composition^[5] G) := hG.iterate_f_omega_is_fast_growing 5
  have hC : (V.C o).bounded_approximation_structure (V.J o) ((iterated_99_composition^[5] G)^[1] b) := by
    rw [Function.iterate_one]
    exact admissible_family_structure.model_bounded.main_approximation_bound_linear_recurrence_and_polynomial_bounds hG hs hd hV.model_bounded_2 o
  have h1 : b ≤ (iterated_99_composition^[5] G)^[1] b := hH.weight_dominate 1 le_rfl
  have h12 : (iterated_99_composition^[5] G)^[1] b ≤ (iterated_99_composition^[5] G)^[12] b := hH.lift_iterate_monotone (by norm_num) le_rfl
  have hL : ∀ c, (V.C o).bounded_approximation_predicate (V.J o) (s.vertex_projection η) ((iterated_99_composition^[5] G)^[2] b)
      ((V.C o).scalar_family_evaluation (V.f o) η c) := fun c =>
    (global_covering_structure.bounded_approximation_structure.scalar_family_evaluation hG (hs.mono h1) hC (s.vertex_projection η) η (fun a => (hV.basis o a).mono h1) c).mono
      (hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (k := 4) (l := 5) (i := 1) (by norm_num) le_rfl)
  have hu : ∀ c, (V.C o).bounded_approximation_predicate (V.J o) (s.vertex_projection η) ((iterated_99_composition^[5] G)^[12] b)
      (sc c • (V.C o).scalar_family_evaluation (V.f o) η c) :=
    fun c => (approximable_by_bounded_polys.smul hH (hL c) (hH.weight_dominate 2 (eval2_homogeneous_scaling_compatible_embedding_lifting c))).up hH (by norm_num)
  have hreg : ∀ c, ((V.C o).build_frame η).is_integral_over_adjoin (sc c • (V.C o).scalar_family_evaluation (V.f o) η c) := fun c =>
    (((V.C o).combined_filtration_bound (fun i => (hV.basis o i).mem) η c).smul (sc c)).1
  have h_mono := hC.mono h12
  have h_mem_divisor_ideal_prod : s.model_bounded ((iterated_99_composition^[5] G)^[12] b) := hs.mono (h1.trans h12)
  have hκ : Nat.card (extended_fiber_index s.σ.g) ≤ (iterated_99_composition^[5] G)^[12] b :=
    hH.up (extended_fiber_index_card_bound hH (i := 0) hs.model.genus_2) (by norm_num)
  have hT : s.degree_bound_extended_vertex_fiber_types ≤ (iterated_99_composition^[5] G)^[12] b := hH.up (graph_data_with_weight_condition.model_bounded.degree_bound_bound hH (i := 0) hs) (by norm_num)
  refine ⟨fun c => ?_, fun γ => ?_⟩
  · rw [ht.eqn c]
    exact hG.bounded_composite_iterate_bound (k := 5) (n := 13) (by norm_num)
      (hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (k := 2) (l := 5) (i := 12) (by norm_num)
        (global_covering_structure.bounded_approximation_structure.size_bound_dual_map hG h_mem_divisor_ideal_prod h_mono η (hu c) (hreg c)))
  · rw [ht.trace γ]
    exact hG.bounded_composite_iterate_bound (k := 5) (n := 13) (by norm_num)
      (hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (k := 2) (l := 5) (i := 12) (by norm_num)
        (global_covering_structure.bounded_approximation_structure.size_bound_product_elements hG h_mono η hκ hu hreg (γ := fun c => (γ c : ℕ))
          fun c => (γ c).isLt.le.trans hT))

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
