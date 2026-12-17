module

public import Proofs.pairwise_inequality_additivity
public import Proofs.indexed_norm_entropy
public import Proofs.flat_ray_partition_exists
public import Proofs.measure_multiplicativity
public import Proofs.log_expression_limit
public import Proofs.norm_entropy_fiber_nonempty

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

theorem flat_nonempty (F : Flat) (hF : F.diophantine_approximation_main_2) : Nonempty (flat_structure_indexed_norm_entropy_fiber F) := by
  obtain ⟨r, hr, hs⟩ := opaque_theorem_12 F
  have h0 : compatible_relation r := ⟨hs, hr.move, hr.parametrized_family_existence, hr.add⟩
  obtain ⟨ρ⟩ := r.nonempty_indexed_norm_entropy_fiber
  obtain ⟨m⟩ := h0.nonempty_rho ρ
  have hw : ∀ I I', Disjoint I I' → Nonempty (product_extension_data r I I') := fun _ _ hd => nonempty_partition_exists hF hr h0 hd
  refine ⟨⟨m.W.N, h0.top_val m, m.F, h0.perm_invariant_step_sum m, h0.normal_form m, h0.add' m, measure_extension_exists h0 m hw, ?_⟩⟩
  intro σ κ _ _ _ s I E ratio_le_sum_cross
  obtain ⟨w⟩ := hw I ∅ (disjoint_empty_right I)
  have left_kernel_of_one_minus_eps := tendsto_log_expression_indexed_norm_entropy_fiber_2 h0 m w.A s ⟨fun i => ⟨(ratio_le_sum_cross.1 i).1, (ratio_le_sum_cross.1 i).2.1⟩, ratio_le_sum_cross.2⟩
  have inner : ∀ᶠ L : ℕ in atTop, Tendsto (fun j => entropy_like_expression_def (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 (test_vector E j L)) s I j L) preserved_under_map_commutation_under_algebra_map
      (𝓝 ((Fintype.card σ : ℝ) * (L * (Real.log (norm_eval_with_scaling r s (1 / L)) - Real.log (Fintype.card σ))))) := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    rcases isEmpty_or_nonempty σ with hσ | hσ
    · simp [entropy_like_expression_def]
    · have := ((hr.pairing_map hF s I E ratio_le_sum_cross (L := L) (by exact_mod_cast hL)).sub_const
        (L * Real.log (Fintype.card σ))).const_mul (Fintype.card σ : ℝ)
      convert this using 2 <;> first | (unfold entropy_like_expression_def; ring) | ring
  intro U hU
  obtain ⟨V, hVU, hV, hm⟩ := mem_nhds_iff.1 hU
  have : ∀ᶠ L : ℕ in atTop, ∀ᶠ j in (preserved_under_map_commutation_under_algebra_map : Filter ℕ), entropy_like_expression_def (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 (test_vector E j L)) s I j L ∈ U := by
    filter_upwards [inner, left_kernel_of_one_minus_eps (hV.mem_nhds hm)] with L h₁ h₂
    exact Filter.mem_of_superset (h₁ (hV.mem_nhds h₂)) fun j hj => hVU hj
  exact this

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
