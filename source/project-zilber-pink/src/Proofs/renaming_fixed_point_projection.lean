module

public import Proofs.renaming_agreement_properties

import Proofs.convex_cone_projection

@[expose] public section

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.kernel_distance_bounds

open katet_metric_space

variable {X : Type} [MulAction equiv_relabeling_as_monodromy_matrix X]

def fixed_set_for_renamings_avoiding (X : Type) [MulAction equiv_relabeling_as_monodromy_matrix X] (Q : equiv_relabeling_as_monodromy_matrix → Finset pair_index_type_entropy_decomposition_determinant → Prop) (J : Finset pair_index_type_entropy_decomposition_determinant) : Set X :=
  {y | ∀ (g : equiv_relabeling_as_monodromy_matrix) (I' : Finset pair_index_type_entropy_decomposition_determinant), Q g I' → Renaming g.1 I' → Disjoint I' J → g • y = y}

theorem fixed_set_monotone (Q : equiv_relabeling_as_monodromy_matrix → Finset pair_index_type_entropy_decomposition_determinant → Prop) : Monotone (fixed_set_for_renamings_avoiding X Q) :=
  fun _ _ hle _ hy g I' hq hg hoff => hy g I' hq hg (Finset.disjoint_of_subset_right hle hoff)

def constraint_stable_under_renaming (Q : equiv_relabeling_as_monodromy_matrix → Finset pair_index_type_entropy_decomposition_determinant → Prop) (A : Finset pair_index_type_entropy_decomposition_determinant) : Prop :=
  ∀ (σ g : equiv_relabeling_as_monodromy_matrix) (S I' I'' : Finset pair_index_type_entropy_decomposition_determinant), Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A, Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹ * g * σ) I''

theorem conjugate_fixed_point_action {σ g : equiv_relabeling_as_monodromy_matrix} {y : X} (h : (σ⁻¹ * g * σ) • y = y) : g • σ • y = σ • y := by
  rw [smul_smul, show g * σ = σ * (σ⁻¹ * g * σ) by group, mul_smul, h]

theorem renaming_preserves_fixed_set {Q : equiv_relabeling_as_monodromy_matrix → Finset pair_index_type_entropy_decomposition_determinant → Prop} {A J J' : Finset pair_index_type_entropy_decomposition_determinant} (hQ : constraint_stable_under_renaming Q A)
    {σ : equiv_relabeling_as_monodromy_matrix} (hσ : related_by_perm_on_finset σ J J') (hA : Disjoint A (J ∪ J')) {y : X} (hy : y ∈ fixed_set_for_renamings_avoiding X Q J) :
    σ • y ∈ fixed_set_for_renamings_avoiding X Q J' := by
  intro g I' hq hg hoff
  obtain ⟨I'', h_index_monotone, left_kernel_of_one_minus_eps, hAI⟩ := renaming_conjugate_disjoint_existence hσ hg
  exact conjugate_fixed_point_action (hy _ I''
    (hQ σ g _ I' I'' hσ.renaming.1 hA (fun B hB => hAI B (hA.mono_left hB)) hq) h_index_monotone (left_kernel_of_one_minus_eps hoff))

variable [MetricSpace X] [katet_metric_space X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X]

theorem global_fixed_point_in_fixed_set_renaming_fixed_point_projection_3 {o : X} (ho : ∀ g : equiv_relabeling_as_monodromy_matrix, g • o = o) (Q : equiv_relabeling_as_monodromy_matrix → Finset pair_index_type_entropy_decomposition_determinant → Prop)
    (J : Finset pair_index_type_entropy_decomposition_determinant) : closed_convex_nonempty (fixed_set_for_renamings_avoiding X Q J) := by
  have h_set_eq_singleton : fixed_set_for_renamings_avoiding X Q J = ⋂ (g) (I') (_ : Q g I' ∧ Renaming g.1 I' ∧ Disjoint I' J),
      {y : X | g • y = y} := by
    ext; simp [fixed_set_for_renamings_avoiding]
  rw [h_set_eq_singleton]
  exact ⟨isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (isometry_smul X g).continuous continuous_id,
    convex_set.convex_set_iInter fun g => convex_set.convex_set_iInter fun _ => convex_set.convex_set_iInter fun _ =>
      equalizer_of_isometries_is_convex_convex_geometry_busemann_3 (isometry_smul X g) isometry_id, ⟨o, by simp [ho]⟩⟩

theorem proj_invariance_under_renaming {o : X} (ho : ∀ g : equiv_relabeling_as_monodromy_matrix, g • o = o) {Q : equiv_relabeling_as_monodromy_matrix → Finset pair_index_type_entropy_decomposition_determinant → Prop}
    {A : Finset pair_index_type_entropy_decomposition_determinant} (hQ : constraint_stable_under_renaming Q A) {u : X}
    (hu : ∀ (g : equiv_relabeling_as_monodromy_matrix) (I' : Finset pair_index_type_entropy_decomposition_determinant), Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J : Finset pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : Disjoint J A) : proj (fixed_set_for_renamings_avoiding X Q J) u = proj (fixed_set_for_renamings_avoiding X Q ∅) u := by
  have cc := global_fixed_point_in_fixed_set_renaming_fixed_point_projection_3 ho Q
  set D : Set X := ⋃ K : Finset pair_index_type_entropy_decomposition_determinant, fixed_set_for_renamings_avoiding X Q (K \ A)
  have hD := (proj_monotone_tendsto (fun K => cc (K \ A))
    (fun _ _ h => fixed_set_monotone Q (Finset.sdiff_subset_sdiff h le_rfl)) u).1
  have hsub : ∀ K, Disjoint K A → fixed_set_for_renamings_avoiding X Q K ⊆ D := fun K hK y hy =>
    Set.mem_iUnion.2 ⟨K, by rwa [Finset.sdiff_eq_self_of_disjoint hK]⟩
  have opaque_X_property_from_group_data : proj (closure D) u ∈ fixed_set_for_renamings_avoiding X Q ∅ := by
    intro g I' hq hg _
    refine proj_closure_in_closed_set_renaming_fixed_point_projection_3 hD (isClosed_eq (isometry_smul X g).continuous continuous_id) u ?_
    rintro y ⟨_, ⟨K, rfl⟩, hy⟩
    obtain ⟨σ, K', hK', hσ⟩ := exists_disjoint_extension (K \ A) (A ∪ I')
    simp only [Finset.disjoint_union_right] at hK'
    have hA : Disjoint A (K \ A ∪ K') :=
      Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, hK'.2.1.symm⟩
    have hmem := renaming_preserves_fixed_set hQ hσ hA hy
    refine ⟨σ • y, hsub K' hK'.2.1 hmem, hmem g I' hq hg hK'.2.2.symm, ?_⟩
    conv_lhs => rw [← hu σ _ hσ.renaming.1 hA, dist_smul]
  have key : ∀ K, Disjoint K A → proj (fixed_set_for_renamings_avoiding X Q K) u = proj (closure D) u := fun K hK =>
    proj_subset_compat (cc K) hD ((hsub K hK).trans subset_closure)
      (fixed_set_monotone Q (Finset.empty_subset K) opaque_X_property_from_group_data)
  rw [key J left_kernel_of_one_minus_eps, key ∅ (Finset.disjoint_empty_left A)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.kernel_distance_bounds
