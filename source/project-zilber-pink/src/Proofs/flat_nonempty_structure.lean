module

public import Proofs.rank_one_bound_additivity
public import Proofs.neron_invariance_limit
public import Proofs.flat_partition_nonempty
public import Proofs.cardinality_decomposition
public import Proofs.entropy_fiber_integrability
public import Proofs.nonempty_solution_fiber

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

theorem flat_nonempty (F : Flat) (hF : F.diophantine_approximation_main_3) : Nonempty (flat_structure_indexed_norm_entropy_fiber F) := by
  obtain ⟨r, hr, hs⟩ := exists_global_limit F
  have h0 : compatible_relation r := ⟨hs, hr.move, hr.error_bound_for_injective_evaluation, hr.add⟩
  obtain ⟨ρ⟩ := r.nonempty_solution_set_indexed_norm_entropy_fiber
  obtain ⟨m⟩ := h0.nonempty_type_exists ρ
  have hw : ∀ I I', Disjoint I I' → Nonempty (product_extension_data r I I') := fun _ _ hd => flat_partition_nonempty hF hr h0 hd
  refine ⟨⟨m.W.N, h0.lift_sum_formula m, m.F, h0.perm_invariant_sum m, h0.normal_form_exists m, h0.add' m, admissible_path_product_multiplicativity_holds h0 m hw, ?_⟩⟩
  intro σ κ _ _ _ s I E boolean_component_weight
  obtain ⟨w⟩ := hw I ∅ (disjoint_empty_right I)
  have left_kernel_of_one_minus_eps := tendsto_log_expression_indexed_norm_entropy_fiber_3 h0 m w.A s ⟨fun i => ⟨(boolean_component_weight.1 i).1, (boolean_component_weight.1 i).2.1⟩, boolean_component_weight.2⟩
  have inner : ∀ᶠ L : ℕ in atTop, Tendsto (fun j => entropy_like_expression_def (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 (test_vector E j L)) s I j L) big_theorem
      (𝓝 ((Fintype.card σ : ℝ) * (L * (Real.log (norm_eval_with_scaling r s (1 / L)) - Real.log (Fintype.card σ))))) := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    rcases isEmpty_or_nonempty σ with hσ | hσ
    · simp [entropy_like_expression_def]
    · have := ((hr.scaled_indicator hF s I E boolean_component_weight (L := L) (by exact_mod_cast hL)).sub_const
        (L * Real.log (Fintype.card σ))).const_mul (Fintype.card σ : ℝ)
      convert this using 2 <;> first | (unfold entropy_like_expression_def; ring) | ring
  intro U hU
  obtain ⟨V, hVU, hV, hm⟩ := mem_nhds_iff.1 hU
  have : ∀ᶠ L : ℕ in atTop, ∀ᶠ j in (big_theorem : Filter ℕ), entropy_like_expression_def (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 (test_vector E j L)) s I j L ∈ U := by
    filter_upwards [inner, left_kernel_of_one_minus_eps (hV.mem_nhds hm)] with L h₁ h₂
    exact Filter.mem_of_superset (h₁ (hV.mem_nhds h₂)) fun j hj => hVU hj
  exact this

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
