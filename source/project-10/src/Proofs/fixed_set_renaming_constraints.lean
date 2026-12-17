module

public import Proofs.permutation_action_renaming
import Proofs.projection_convergence_convex_cone

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.kernel_distance_bounds
open katet_metric_space

variable {X : Type} [MulAction equiv_relabeling_as_monodromy_matrix X]

def fixed_set_for_renamings_avoiding (X : Type) [MulAction equiv_relabeling_as_monodromy_matrix X] (Q : equiv_relabeling_as_monodromy_matrix → Finset pair_index_type_entropy_decomposition_determinant → Prop) (J : Finset pair_index_type_entropy_decomposition_determinant) : Set X :=
  {y | ∀ (g : equiv_relabeling_as_monodromy_matrix) (I' : Finset pair_index_type_entropy_decomposition_determinant), Q g I' → Renaming g.1 I' → Disjoint I' J → g • y = y}

theorem fixed_set_antitone_in_constraint (Q : equiv_relabeling_as_monodromy_matrix → Finset pair_index_type_entropy_decomposition_determinant → Prop) : Monotone (fixed_set_for_renamings_avoiding X Q) :=
  fun _ _ left_kernel_of_one_minus_eps _ hy g I' hQ hg hd => hy g I' hQ hg (hd.mono_right left_kernel_of_one_minus_eps)

def constraint_stable_under_renaming (Q : equiv_relabeling_as_monodromy_matrix → Finset pair_index_type_entropy_decomposition_determinant → Prop) (A : Finset pair_index_type_entropy_decomposition_determinant) : Prop :=
  ∀ (σ g : equiv_relabeling_as_monodromy_matrix) (S I' I'' : Finset pair_index_type_entropy_decomposition_determinant), Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A, Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹ * g * σ) I''

theorem conjugate_fixed_implies_renamed_fixed {σ g : equiv_relabeling_as_monodromy_matrix} {y : X} (h : (σ⁻¹ * g * σ) • y = y) : g • σ • y = σ • y := by
  rw [← mul_smul, ← mul_inv_cancel_left σ (g * σ), mul_smul, ← mul_assoc, h]

theorem renaming_maps_fixed_set {Q : equiv_relabeling_as_monodromy_matrix → Finset pair_index_type_entropy_decomposition_determinant → Prop} {A J J' : Finset pair_index_type_entropy_decomposition_determinant} (hQ : constraint_stable_under_renaming Q A) {σ : equiv_relabeling_as_monodromy_matrix}
    (hσ : related_by_perm_on_finset σ J J') (hA : Disjoint A (J ∪ J')) {y : X} (hy : y ∈ fixed_set_for_renamings_avoiding X Q J) : σ • y ∈ fixed_set_for_renamings_avoiding X Q J' := by
  intro g I' q hg hd
  obtain ⟨I'', hg', left_kernel_of_one_minus_eps, hB⟩ := renaming_conjugation_disjointness hσ hg
  exact conjugate_fixed_implies_renamed_fixed (hy _ I'' (hQ σ g _ I' I'' hσ.renaming.1 hA (fun B hBA => hB B (hA.mono_left hBA)) q)
    hg' (left_kernel_of_one_minus_eps hd))

variable [MetricSpace X] [katet_metric_space X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X]

theorem global_fixed_point_in_fixed_set_renaming_fixed_point_projection_2 {o : X} (ho : ∀ g : equiv_relabeling_as_monodromy_matrix, g • o = o) (Q : equiv_relabeling_as_monodromy_matrix → Finset pair_index_type_entropy_decomposition_determinant → Prop) (J : Finset pair_index_type_entropy_decomposition_determinant) :
    closed_convex_nonempty (fixed_set_for_renamings_avoiding X Q J) := by
  refine ⟨?_, fun x hx y hy t ht g I' q hg hd => ?_, o, fun g _ _ _ _ => ho g⟩
  · simp only [fixed_set_for_renamings_avoiding, Set.ofPred_forall]
    refine isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
  · rw [geodesic_smul_compat g x y ht, hx g I' q hg hd, hy g I' q hg hd]

theorem projection_ignores_disjoint_constraints {o : X} (ho : ∀ g : equiv_relabeling_as_monodromy_matrix, g • o = o) {Q : equiv_relabeling_as_monodromy_matrix → Finset pair_index_type_entropy_decomposition_determinant → Prop} {A : Finset pair_index_type_entropy_decomposition_determinant}
    (hQ : constraint_stable_under_renaming Q A) {u : X}
    (hu : ∀ (g : equiv_relabeling_as_monodromy_matrix) (I' : Finset pair_index_type_entropy_decomposition_determinant), Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J : Finset pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : Disjoint J A) : proj (fixed_set_for_renamings_avoiding X Q J) u = proj (fixed_set_for_renamings_avoiding X Q ∅) u := by
  have cc := global_fixed_point_in_fixed_set_renaming_fixed_point_projection_2 ho Q
  let D : Set X := ⋃ J : Finset pair_index_type_entropy_decomposition_determinant, fixed_set_for_renamings_avoiding X Q (J \ A)
  have hD : closed_convex_nonempty (closure D) :=
    (proj_tendsto_union_closure (fun J => cc (J \ A))
      (fun _ _ h => fixed_set_antitone_in_constraint Q (Finset.sdiff_subset_sdiff h le_rfl)) u).1
  have sub : ∀ J, Disjoint J A → fixed_set_for_renamings_avoiding X Q J ⊆ D := fun J left_kernel_of_one_minus_eps =>
    Set.subset_iUnion_of_subset J (by rw [Finset.sdiff_eq_self_of_disjoint left_kernel_of_one_minus_eps])
  have fixed : proj (closure D) u ∈ fixed_set_for_renamings_avoiding X Q ∅ := fun g I' q hg _ => by
    refine proj_closure_in_closed_set_renaming_fixed_point_projection_2 (L := {y | g • y = y}) hD
      (isClosed_eq (isometry_smul X g).continuous continuous_id) u fun y hy => ?_
    obtain ⟨J, hy⟩ := Set.mem_iUnion.1 hy
    obtain ⟨σ, J', exists_independent_single_family, hσ⟩ := exists_disjoint_renaming (J \ A) (A ∪ I')
    simp only [Finset.disjoint_union_right] at exists_independent_single_family
    have hA : Disjoint A (J \ A ∪ J') := Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, exists_independent_single_family.2.1.symm⟩
    have mem := renaming_maps_fixed_set hQ hσ hA hy
    refine ⟨σ • y, sub J' exists_independent_single_family.2.1 mem, mem g I' q hg exists_independent_single_family.2.2.symm, le_of_eq ?_⟩
    rw [← dist_smul σ u y, hu σ _ hσ.renaming.1 hA]
  have over_rationals_type : ∀ J, Disjoint J A → proj (fixed_set_for_renamings_avoiding X Q J) u = proj (closure D) u := fun J left_kernel_of_one_minus_eps =>
    proj_subset_compat (cc J) hD ((sub J left_kernel_of_one_minus_eps).trans subset_closure) (fixed_set_antitone_in_constraint Q (Finset.empty_subset J) fixed)
  rw [over_rationals_type J left_kernel_of_one_minus_eps, over_rationals_type ∅ (Finset.disjoint_empty_left A)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.kernel_distance_bounds
