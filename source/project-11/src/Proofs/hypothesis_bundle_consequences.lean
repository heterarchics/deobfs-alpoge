import Proofs.group_action_approx_independence
import Proofs.permutation_action_renaming
import Proofs.hypotheses_bundle_proof
import Proofs.homogeneous_poly_hypothesis

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.group_action_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

theorem extend_independence_from_main_hypothesis (hV : main_hypothesis_conjunction_multivariate_polynomial_homogeneous) : extend_independence_prop := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, witness_p, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p h_field_cond_2 h_param h_disjoint_surj_2
  obtain ⟨⟨J, left_kernel_of_one_minus_eps⟩, -⟩ := h_disjoint_surj_2.1
  obtain ⟨g, K, hK, hex⟩ := probabilistic_independence_bounds.exists_disjoint_renaming (J \ I') (I ∪ I')
  obtain ⟨-, hKI, disjoint_k_iprime⟩ : Disjoint K (J \ I') ∧ Disjoint K I ∧ Disjoint K I' := by
    simpa [Finset.disjoint_union_right] using hK
  have hfix : apply_function_to_family g V = V := funext fun α =>
    probabilistic_independence_bounds.Renaming.renaming_fixes_disjoint (probabilistic_independence_bounds.related_by_perm_on_finset.renaming hex).1
      (Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, disjoint_k_iprime⟩) (h_field_cond_2 α)
  have apply_extension := witness_p q V E₀ p h_disjoint_surj_2 (fun α => ⟨I', h_field_cond_2 α⟩) g
  rw [hfix] at apply_extension
  refine ⟨fun α => loc_rename g (E₀ α), apply_extension, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) ((J ∩ I' ∪ J \ I' : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
    rwa [Finset.union_comm, Finset.sdiff_union_inter]
  have matrix_j_def : Disjoint (J ∩ I') (J \ I' ∪ K) :=
    Finset.disjoint_union_right.2
      ⟨(Finset.disjoint_sdiff_inter J I').symm, (disjoint_k_iprime.mono_right Finset.inter_subset_right).symm⟩
  refine probabilistic_independence_bounds.indep_of_disjoint_supports_probabilistic_independence_bounds (probabilistic_independence_bounds.related_by_perm_on_finset.depends_on_renaming_transfer hex matrix_j_def hJ')
    (probabilistic_independence_bounds.kernel_distance_bounds.reindex_depends_on I) ?_
  exact Finset.disjoint_union_left.2
    ⟨h_param.symm.mono_left Finset.inter_subset_right, hKI⟩

theorem twist_to_approx_from_hypotheses_bundle (hW : hypotheses_bundle) : twist_to_approx_prop := by
  obtain ⟨-, -, -, -, -, -, -, h_approx_monotone, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine h_approx_monotone S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => loc_rename g⁻¹ (E α) ω, g⁻¹ • w, hind, fun h hh => ?_, ?_⟩
  · have hT : loc_rename (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc loc_rename (g * h * g⁻¹) (fun ω α => E α ω)
          = loc_rename g (loc_rename h (loc_rename g⁻¹ (fun ω α => E α ω))) := rfl
        _ = loc_rename (g * g⁻¹) (fun ω α => E α ω) := congrArg (loc_rename g) hh
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α]
  · have hr : A.res_functorial_map P (g⁻¹ • y) = g⁻¹ • A.res_functorial_map P y := adelic_structure.equivariant_under_to P g⁻¹ y
    rw [hr, _root_.dist_smul]
    exact hd

theorem monotone_in_e_antitone_p_m_from_bundle (hW : hypotheses_bundle) : monotone_in_e_antitone_p_m := by
  obtain ⟨-, -, -, -, -, -, -, h_approx_monotone, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine h_approx_monotone S m m' _ _ hS hm fun P _ hq E hE => ?_
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩

end multivariate_polynomial_homogeneous.group_action_approximation
