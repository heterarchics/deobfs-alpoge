module
public import Proofs.field_structure_predicates
public import Proofs.residual_pairing_preservation
public import Proofs.field_pair_relation
public import Proofs.galois_approximation_isometry
public import Proofs.row_update_invariants
public import Proofs.convex_cone_partial_sums
public import Proofs.vojta_zmod_two_decomposition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.gauss_sum_relation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem relation_sum_closed {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Ξ h_dense_subspace : W.M.F} (h_stabilizer_15 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace)
    {ι : Type} (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (u i)) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (span_of_finset_pairwise s u) := by
  apply step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.zeta_triple_ordering_one h_stabilizer_15
  have h₁ := pairing_finset_sum Ξ s u
  have h₂ := pairing_finset_sum h_dense_subspace s u
  have h₀ : ∑ i ∈ s, (fin_sum_inclusion Ξ (u i) + fin_sum_inclusion h_dense_subspace (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hermitian_trace_form_symmetric Ξ, hermitian_trace_form_symmetric h_dense_subspace]; exact step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.theta_proportionality h_stabilizer_15 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [hermitian_trace_form_symmetric (span_of_finset_pairwise s u) Ξ, hermitian_trace_form_symmetric (span_of_finset_pairwise s u) h_dense_subspace]
  linarith

theorem relation_composition_gauss_sum_relation_bounds {B : partition_block} {Γ Δ : Type} {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : B.is_compatible_with Z)
    (hf : measurable_wrt Z' Z) : B.is_compatible_with Z' := by
  obtain ⟨⟨I, hI⟩, hc⟩ := h
  exact ⟨⟨I, fun x y hxy => hf x y (hI hxy)⟩, fun x y hxy => hf x y (hc hxy)⟩

theorem relation_top_evaluation {w : main_construction_data_additive_combinatorics_sieve L} (p : transcendental_witness L) {B : partition_block} {Γ Δ : Type} {Y : saturation_set → Δ} (h_sl3_instance : B.Is Y)
    {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : B.is_compatible_with Z) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top (w.A.res p.1.P)) (B.neg_2 (w.A.res p.1.P)) (gamma_condition (w.A.res p.1.P) Z) := by
  haveI : w.W.IsDense := w.tomasking_structure.is_dense_field_ext
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.top w.W) (B.neg_2 w.W) := field_pair_satisfies_condition w.tomasking_structure B
  have hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.neg_2 w.W) (gamma_condition w.W Z) :=
    (admissibility_of w.tomasking_structure B (loc_implies_of_construction one_point_weighted_sum_probabilistic_independence_bounds.1) (stabilizer_of_coloring.identity_lift_in_equivalence_class (W_Z_satisfies_predicate one_point_weighted_sum_probabilistic_independence_bounds.1) one_point_weighted_sum_probabilistic_independence_bounds)).1
  have htop : B.top w.W = gamma_condition w.W Y := by
    have hB' : Setoid.ker Y = B.projection_2 := h_sl3_instance
    unfold gamma_condition partition_block.top
    rw [hB']
  have hu : field_surj_onto w.tomasking_structure (B.top w.W) := by
    rw [htop]
    exact loc_implies_property h_sl3_instance.unit_avoidance_subset
  have hu' : field_surj_onto w.tomasking_structure (B.neg_2 w.W) := element_of_type_B_satisfies_property B
  have hr : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (B.top w.W)) (w.field_map p (B.neg_2 w.W)) := by
    simpa only [one_smul] using residual_preserves_pairing_of_scaled_components w.tomasking_structure p B 1
  have hk := (frobenius_map_preserves_structure w.tomasking_structure p hu hu' h_le_two_s_minus_t h_le_two_s_minus_t hy hr).1
  rwa [residual_preserves_top w.tomasking_structure p B, residual_preserves_bottom w.tomasking_structure p B, projection_commutes_with_local_section w.tomasking_structure p one_point_weighted_sum_probabilistic_independence_bounds.1] at hk

theorem main_relation_conclusion {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation} {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → saturation_set → uniform_ball w.D ω} (hG : field_structure_predicates K algebraic_closure_Q_in_C a Λ X pos ω W) {k : equiv_relabeling_as_monodromy_matrix} {fast_growth_property global_growth_estimate : partition_block}
    (hk : ∀ γ, loc_action k (X γ) = extend_family_by_positions w X pos W γ) (local_witness : ∀ α, loc_action k (W α) = W α)
    (hBX : fast_growth_property.Is (fun o α => X (pos α) o)) (h_wronskian_vanish : global_growth_estimate.Is (fun o α => W α o))
    (h_remaining_hyp : global_growth_estimate.is_compatible_with (fun o γ => X γ o))
    (h_galois_stab : fast_growth_property.is_compatible_with (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (fast_growth_property.top (w.A.res p.1.P)) (fast_growth_property.neg_2 (w.A.res p.1.P)) (convex_combination_probabilistic_independence_bounds_3 (w.A.res p.1.P) (fun α => compose_projection_inclusion p (W α)) t) ∧
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (fast_growth_property.top (w.A.res p.1.P)) (fast_growth_property.neg_2 (w.A.res p.1.P)) (global_growth_estimate.top (w.A.res p.1.P)) := by
  have h_tendsto_4 : fast_growth_property.is_compatible_with (fun o α => W α o) :=
    relation_composition_gauss_sum_relation_bounds h_galois_stab fun o o' h => congrArg Prod.snd h
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (fast_growth_property.top (w.A.res p.1.P)) (fast_growth_property.neg_2 (w.A.res p.1.P)) := partition_block.weight_inverse_exists fast_growth_property
  refine ⟨?_, ?_⟩
  · unfold convex_combination_probabilistic_independence_bounds_3
    refine relation_sum_closed h_le_two_s_minus_t _ fun α _ => h_le_two_s_minus_t.mirror_smul_x ?_ _
    refine relation_top_evaluation p hBX (relation_composition_gauss_sum_relation_bounds h_tendsto_4 fun o o' h => ?_)
    show p.1.ι (w.twisted_module_map 1 (W α) o) = p.1.ι (w.twisted_module_map 1 (W α) o')
    have h2 : W α o = W α o' := congrFun h α
    simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map, h2]
  · have htop : global_growth_estimate.top (w.A.res p.1.P) = gamma_condition (w.A.res p.1.P) (fun o α => W α o) := by
      have hB' : Setoid.ker (fun o α => W α o) = global_growth_estimate.projection_2 := h_wronskian_vanish
      unfold gamma_condition partition_block.top
      rw [hB']
    rw [htop]
    exact relation_top_evaluation p hBX h_tendsto_4

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.gauss_sum_relation_bounds
