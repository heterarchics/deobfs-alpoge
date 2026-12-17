import Proofs.permutation_action_renaming
import Proofs.axiom_conjunction_holds
import Proofs.q_power_monotonicity_3
import Proofs.sieve_bilinear_independence

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E
open entropy_decomposition_determinant.probabilistic_independence_bounds (prod_mk_2 coordinate_projection_probabilistic_independence_bounds)

theorem depends_on_subset {Γ : Type} {E : product_finite_type → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn E (I : Set pair_index_type_entropy_decomposition_determinant)) : probabilistic_independence_bounds.measurable_wrt E (coordinate_projection_probabilistic_independence_bounds I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

theorem is_fixed_by_group_element.renaming_fixes_disjoint {Γ : Type} {E : product_finite_type → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} {g : exists_renaming_subgroup} (k : is_fixed_by_group_element I g) (h : DependsOn E (I : Set pair_index_type_entropy_decomposition_determinant)) :
    loc_rename g E = E := funext fun ω => depends_on_subset h _ _ (congrFun k ω)

theorem is_fixed_by_group_element.mono {I I' : Finset pair_index_type_entropy_decomposition_determinant} {g : exists_renaming_subgroup} (k : is_fixed_by_group_element I g) (h : I' ⊆ I) : is_fixed_by_group_element I' g :=
  k.renaming_fixes_disjoint ((probabilistic_independence_bounds.independent_family_measure.reindex_depends_on I').mono (Finset.coe_subset.2 h))

theorem is_fixed_by_group_element.mul {I : Finset pair_index_type_entropy_decomposition_determinant} {g h : exists_renaming_subgroup} (k : is_fixed_by_group_element I g) (k' : is_fixed_by_group_element I h) : is_fixed_by_group_element I (g * h) :=
  (congrArg (loc_rename g) k').trans k

theorem is_fixed_by_group_element.one_inv_x {I : Finset pair_index_type_entropy_decomposition_determinant} {g : exists_renaming_subgroup} (k : is_fixed_by_group_element I g) : is_fixed_by_group_element I g⁻¹ :=
  (congrArg (loc_rename g⁻¹) k).symm.trans (funext fun ω => congrArg (coordinate_projection_probabilistic_independence_bounds I) (g.1.symm_apply_apply ω))

theorem group_independence_transfer_sieve_bilinear_intersection_axioms_2 : group_independence_transfer_sieve_bilinear_intersection_axioms_3 := by
  intro Γ E I K K' g hI hK dep depends_on_union_smul ind
  have derivation_i := probabilistic_independence_bounds.independent_family_measure.reindex_depends_on I
  have keep : is_fixed_by_group_element I g := probabilistic_independence_bounds.Renaming.renaming_fixes_disjoint (probabilistic_independence_bounds.related_by_perm_on_finset.renaming depends_on_union_smul).1 hI.symm derivation_i
  have normalized_aeval : Indep (loc_rename g E) (coordinate_projection_probabilistic_independence_bounds I) := keep ▸ ind.loc_rename g
  have both : DependsOn (prod_mk_2 (loc_rename g E) (coordinate_projection_probabilistic_independence_bounds I)) ((I ∪ K' : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e =>
    Prod.ext (depends_on_union_smul.depends_on_renaming_transfer hI dep e) (derivation_i fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
  have union_translated_tiles := probabilistic_independence_bounds.indep_of_disjoint_supports_probabilistic_independence_bounds (probabilistic_independence_bounds.independent_family_measure.reindex_depends_on K) both
    (Finset.disjoint_union_right.2 ⟨(hI.mono_right Finset.subset_union_left).symm, hK.symm⟩)
  refine ⟨keep, (union_translated_tiles.shift_assoc normalized_aeval).2.mono (fun _ _ e => e) fun _ _ e => funext fun n => ?_⟩
  rcases Finset.mem_union.1 n.2 with h | h
  exacts [congrFun (congrArg Prod.snd e) ⟨n, h⟩, congrFun (congrArg Prod.fst e) ⟨n, h⟩]

theorem modular_independence_extension_sieve_bilinear_intersection_axioms_2 : modular_independence_extension_sieve_bilinear_intersection_axioms_3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, witness_p, -⟩ := all_axioms_conjunction_holds
  intro σ _ _ q _ V I I' E₀ p h_field_cond_2 h_param h_disjoint_surj_2
  obtain ⟨⟨J, left_kernel_of_one_minus_eps⟩, -⟩ := h_disjoint_surj_2.1
  obtain ⟨g, K, hK, hex⟩ := probabilistic_independence_bounds.exists_disjoint_renaming (J \ I') (I ∪ I')
  have h_aeval_eq_20 := (probabilistic_independence_bounds.related_by_perm_on_finset.renaming hex).1
  have hdisj : Disjoint (J \ I' ∪ K) I' := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).2 hx'
    · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
  have hfix : transformed_process g V = V := funext fun α => probabilistic_independence_bounds.Renaming.renaming_fixes_disjoint h_aeval_eq_20 hdisj (h_field_cond_2 α)
  have apply_extension := witness_p q V E₀ p h_disjoint_surj_2 (fun α => ⟨I', h_field_cond_2 α⟩) g
  rw [hfix] at apply_extension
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
  have not_indep_x : DependsOn (fun ω α => loc_rename g (E₀ α) ω) (((J ∩ I' ∪ K : Finset pair_index_type_entropy_decomposition_determinant)) : Set pair_index_type_entropy_decomposition_determinant) :=
    probabilistic_independence_bounds.related_by_perm_on_finset.depends_on_renaming_transfer hex matrix_j_def hJ'
  refine ⟨fun α => loc_rename g (E₀ α), J ∩ I' ∪ K, apply_extension, ?_, fun α ω ω' e => congrFun (not_indep_x e) α⟩
  rw [Finset.disjoint_left] at hK h_param ⊢
  intro x hxI hx
  rcases Finset.mem_union.1 hx with hx | hx
  · exact h_param hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))

private theorem approx_map_preserves_norm {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (g : exists_renaming_subgroup) (z : W.M.F) :
    norm_from_origin (W.map_4 g z).shift_by_neg_mean = norm_from_origin z.shift_by_neg_mean := by
  have e : (W.map_4 g z).shift_by_neg_mean = W.map_4 g z.shift_by_neg_mean := by rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, W.action_preserves_admissible_group_action]; rfl
  rw [e, normed_smul_metric_space.norm_from_origin, normed_smul_metric_space.norm_from_origin, ← (W.action_isometry_admissible_group_action g).dist_eq z.shift_by_neg_mean 0, W.action_fixes_zero]

private theorem approx_map_distance_bound {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (g : exists_renaming_subgroup) (z : W.M.F) :
    dist z (W.map_4 g z) ≤ 2 * norm_from_origin z.shift_by_neg_mean := by
  have e : dist z (W.map_4 g z) = dist z.shift_by_neg_mean (W.map_4 g z.shift_by_neg_mean) := by
    rw [← step_function_structure_entropy_decomposition_determinant.shift_preserves_distance_orthogonal_pair_lattice_steps z (W.map_4 g z) (-z.step_mean)]
    rfl
  have e0 : dist 0 (W.map_4 g z.shift_by_neg_mean) = norm_from_origin z.shift_by_neg_mean := by
    rw [← W.action_fixes_zero g, (W.action_isometry_admissible_group_action g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.shift_by_neg_mean (W.map_4 g z.shift_by_neg_mean) ≤ dist z.shift_by_neg_mean 0 + dist 0 (W.map_4 g z.shift_by_neg_mean) := dist_triangle _ _ _
    _ = 2 * norm_from_origin z.shift_by_neg_mean := by rw [e0, two_mul]; rfl

private theorem alt_approx_preserves_norm {A : masking_structure} (P : A.pair_type_of_A_F) (y : A.M.F) :
    norm_from_origin (A.fiber_map_x P y).shift_by_neg_mean = norm_from_origin y.shift_by_neg_mean := by
  change norm_from_origin ((A.fiber_map_x P y).is_unit_translation (-(A.fiber_map_x P y).step_mean)) = norm_from_origin (y.is_unit_translation (-y.step_mean))
  rw [masking_structure.map_preserves_lattice_configuration_box_element_3, ← masking_structure.proj_translation, masking_structure.map_preserves_lattice_configuration_box_element_4]

theorem sieve_implies_combined_approximation_bound : main_implies_combined_bound := by
  intro density_zero_filter A n S 𝒜 _ _ F I₀ I g y e p m m' scaled_level_bound_from_approximation free
  refine (density_zero_filter S).mono ((density_zero_filter S).and scaled_level_bound_from_approximation free) le_rfl fun P _ ⟨hx, E, hE, Γ, V, hV, fix⟩ => ?_
  obtain ⟨x, hfix, hd⟩ := hx E hE
  have hr : A.fiber_map_x P (g • y) = g • A.fiber_map_x P y := masking_structure.equivariant_under_to P g y
  have hd' : dist (g • A.fiber_map_x P y) (g • x) ≤ e := by rwa [_root_.dist_smul]
  refine ⟨Γ, V, g • x, hV, fun h k e => ?_, fun h _ _ => ?_, hr ▸ hd'⟩
  · have := hfix (g⁻¹ * h * g) fun α =>
      (congrArg (loc_rename g⁻¹) (fix h k e α)).trans (funext fun ω => congrArg (E α) (g.1.symm_apply_apply ω))
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this
  · have hz : dist (g • A.fiber_map_x P y) (h • g • A.fiber_map_x P y) ≤ _ := approx_map_distance_bound (A.residue_map_abbrev P) h (g • A.fiber_map_x P y)
    have hc : norm_from_origin (g • A.fiber_map_x P y).shift_by_neg_mean = norm_from_origin y.shift_by_neg_mean := (approx_map_preserves_norm (A.residue_map_abbrev P) g (A.fiber_map_x P y)).trans (alt_approx_preserves_norm P y)
    have h₁ := dist_triangle4 (g • x) (g • A.fiber_map_x P y) (h • g • A.fiber_map_x P y) (h • g • x)
    have h₂ : dist (h • g • A.fiber_map_x P y) (h • g • x) ≤ e := by rwa [_root_.dist_smul]
    rw [dist_comm] at hd'
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
