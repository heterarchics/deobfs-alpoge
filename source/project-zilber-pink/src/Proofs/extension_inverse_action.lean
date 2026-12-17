import Proofs.orbit_symmetry_extension
import Proofs.renaming_agreement_properties

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultraproduct_transfer_framework.polynomial_function_family.zmod_equidistribution_main
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.structure_lt_m bounded_height_framework.E.ultraproduct_transfer_framework

theorem independent_extension_over_finite_field_extension_inverse_action_properties (hV : all_axioms_conjunction_approximation_framework) : independent_extension_over_finite_field_axioms_hypotheses_approximation_properties := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, witness_p, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p h_field_cond h_param h_disjoint_surj_3
  obtain ⟨⟨J, left_kernel_of_one_minus_eps⟩, -⟩ := h_disjoint_surj_3.1
  obtain ⟨g, K, hK, hex⟩ := probabilistic_independence_bounds.exists_disjoint_extension (J \ I') (I ∪ I')
  have h_aeval_eq_13 := (probabilistic_independence_bounds.related_by_perm_on_finset.renaming hex).1
  have hdisj : Disjoint (J \ I' ∪ K) I' := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).2 hx'
    · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
  have hfix : transformed_process g V = V := funext fun α => probabilistic_independence_bounds.Renaming.renaming_fixes_independent_probabilistic_independence_bounds h_aeval_eq_13 hdisj (h_field_cond α)
  have apply_extension := witness_p q V E₀ p h_disjoint_surj_3 (fun α => ⟨I', h_field_cond α⟩) g
  rw [hfix] at apply_extension
  refine ⟨fun α => loc_action g (E₀ α), apply_extension, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) (((J ∩ I' ∪ J \ I' : Finset pair_index_type_entropy_decomposition_determinant)) : Set pair_index_type_entropy_decomposition_determinant) := by
    have e : J ∩ I' ∪ J \ I' = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [e]; exact left_kernel_of_one_minus_eps
  have matrix_j_def : Disjoint (J ∩ I') (J \ I' ∪ K) := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    have h_mem_right := (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx' with hx' | hx'
    · exact (Finset.mem_sdiff.1 hx').2 h_mem_right
    · exact hK hx' (Finset.mem_union_right _ (Finset.mem_union_right _ h_mem_right))
  have not_indep_x : DependsOn (fun ω α => loc_action g (E₀ α) ω) (((J ∩ I' ∪ K : Finset pair_index_type_entropy_decomposition_determinant)) : Set pair_index_type_entropy_decomposition_determinant) :=
    probabilistic_independence_bounds.related_by_perm_on_finset.depends_on_transfer_disjoint hex matrix_j_def hJ'
  refine probabilistic_independence_bounds.indep_of_disjoint_index_sets not_indep_x (probabilistic_independence_bounds.kernel_distance_bounds.depends_on_projection I) ?_
  rw [Finset.disjoint_left] at hK h_param ⊢
  intro x hx hxI
  rcases Finset.mem_union.1 hx with hx | hx
  · exact h_param hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))

theorem inverse_action_parameter_compatibility_extension_inverse_action_properties (hW : all_hypotheses_conjunction_approximation_framework) : inverse_action_parameter_compatibility_axioms_hypotheses_approximation_properties := by
  obtain ⟨-, -, -, -, -, -, -, h_approx_monotone, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine h_approx_monotone S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => loc_action g⁻¹ (E α) ω, g⁻¹ • w, hind, ?_, ?_⟩
  · intro h hh
    have hT : loc_action (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc loc_action (g * h * g⁻¹) (fun ω α => E α ω) = loc_action g (loc_action h (loc_action g⁻¹ (fun ω α => E α ω))) := rfl
        _ = loc_action g (loc_action g⁻¹ (fun ω α => E α ω)) := congrArg (loc_action g) hh
        _ = loc_action (g * g⁻¹) (fun ω α => E α ω) := rfl
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    have hfix : (g * h * g⁻¹) • w = w := hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hfix]
  · have hr : A.field_map P (g⁻¹ • y) = g⁻¹ • A.field_map P y := matroid_structure_entropy_decomposition_determinant_3.restriction_commutes_with_map P g⁻¹ y
    rw [hr, _root_.dist_smul]
    exact hd

theorem monotonicity_approximation_property_extension_inverse_action_properties (hW : all_hypotheses_conjunction_approximation_framework) : monotonicity_approximation_property_axioms_hypotheses_approximation_properties := by
  obtain ⟨-, -, -, -, -, -, -, h_approx_monotone, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine h_approx_monotone S m m' _ _ hS hm ?_
  intro P _ hq E hE
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩

theorem axioms_imply_extension_property : axioms_hypotheses_imply_independent_extension := fun hV _ => independent_extension_over_finite_field_extension_inverse_action_properties hV
theorem axioms_imply_inverse_action_parameter : axioms_hypotheses_imply_inverse_action_compatibility := fun _ hW => inverse_action_parameter_compatibility_extension_inverse_action_properties hW
theorem implication_chain_one_extension_inverse_action_properties : axioms_hypotheses_imply_monotonicity_approximation := fun _ hW => monotonicity_approximation_property_extension_inverse_action_properties hW

end bounded_height_framework.E.ultraproduct_transfer_framework.polynomial_function_family.zmod_equidistribution_main
