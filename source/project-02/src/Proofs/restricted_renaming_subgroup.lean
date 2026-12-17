module

public import Proofs.renaming_subgroup

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant
namespace restricted_renaming_subgroup

theorem renaming_fixes_outside_support_restricted_renaming_subgroup_2 {g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} {S : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g S) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant)
    {n : pair_index_type_entropy_decomposition_determinant} (hn : n ∉ S) : g ω n = ω n := congrFun (hg.1 ω) ⟨n, hn⟩

theorem renaming_preserves_disjoint_condition {g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} {S I : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g S)
    (hd : Disjoint S I) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) : submodule_family_from_aux I (g ω) ω :=
  funext fun n => renaming_fixes_outside_support_restricted_renaming_subgroup_2 hg ω (Finset.disjoint_right.1 hd n.2)

private theorem renaming_commute_on_disjoint_support {g h : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} {S T : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) {n : pair_index_type_entropy_decomposition_determinant} (hn : n ∉ T) :
    g (h ω) n = h (g ω) n := by
  rw [renaming_fixes_outside_support_restricted_renaming_subgroup_2 hh _ hn]
  by_cases hS : n ∈ S
  · exact congrFun (hg.2 _ _ (renaming_preserves_disjoint_condition hh hd.symm ω)) ⟨n, hS⟩
  · rw [renaming_fixes_outside_support_restricted_renaming_subgroup_2 hg _ hS, renaming_fixes_outside_support_restricted_renaming_subgroup_2 hg _ hS, renaming_fixes_outside_support_restricted_renaming_subgroup_2 hh _ hn]

theorem renaming_disjoint_commute {g h : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} {S T : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  ext1 ω
  funext n
  by_cases hn : n ∈ T
  · exact (renaming_commute_on_disjoint_support hh hg hd.symm ω (Finset.disjoint_right.1 hd hn)).symm
  · exact renaming_commute_on_disjoint_support hg hh hd ω hn

theorem rename_conjugate {s g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} {T T' : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g T)
    (h_move_eq_2 : (submodule_family_from_aux T).move s = submodule_family_from_aux T') (hoff : (sqrt_2 T).move s = sqrt_2 T') : Renaming (s * g * s⁻¹) T' := by
  rw [Renaming, ← h_move_eq_2, ← hoff]
  refine ⟨fun ω => ?_, fun ω ω' hω => ?_⟩
  · change sqrt_2 T (s.symm (s (g (s.symm ω)))) (s.symm ω)
    rw [s.symm_apply_apply]
    exact hg.1 _
  · change submodule_family_from_aux T (s.symm (s (g (s.symm ω)))) (s.symm (s (g (s.symm ω'))))
    rw [s.symm_apply_apply, s.symm_apply_apply]
    exact hg.2 _ _ hω

theorem support_antitone_subset {I J : Finset pair_index_type_entropy_decomposition_determinant} (h : I ⊆ J) : submodule_family_from_aux J ≤ submodule_family_from_aux I :=
  fun _ _ e => funext fun n => congrFun e ⟨n, h n.2⟩

theorem subgroup_monotone_in_support {Z Z' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (h : Z ≤ Z') : stab_u Z ≤ stab_u Z' := fun _ hg ω => h (hg ω)

variable (I I' : Finset pair_index_type_entropy_decomposition_determinant)

def finset_membership_weight (S : Finset pair_index_type_entropy_decomposition_determinant) : Subgroup (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) :=
  stab_u (submodule_family_from_aux (I ∩ I')) ⊓ (renaming_subgroup (S \ (I \ I'))).subgroupOf (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)

variable {I I'}

theorem restricted_renaming_membership {S : Finset pair_index_type_entropy_decomposition_determinant} {g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant} :
    g ∈ finset_membership_weight I I' S ↔ g ∈ stab_u (submodule_family_from_aux (I ∩ I')) ∧ Renaming g.1 (S \ (I \ I')) := Iff.rfl

theorem restricted_renaming_monotone : Monotone (finset_membership_weight I I') := fun _ _ h _ hg =>
  restricted_renaming_membership.2 ⟨hg.1, (restricted_renaming_membership.1 hg).2.mono (Finset.sdiff_subset_sdiff_left _ h)⟩

theorem restricted_renaming_le_support_subgroup (S : Finset pair_index_type_entropy_decomposition_determinant) : finset_membership_weight I I' S ≤ stab_u (submodule_family_from_aux I) := fun g hg ω => funext fun n => by
  obtain ⟨hstab, h_aeval_eq_20⟩ := restricted_renaming_membership.1 hg
  by_cases hn : n.1 ∈ I'
  · exact congrFun (hstab ω) ⟨n, Finset.mem_inter.2 ⟨n.2, hn⟩⟩
  · exact renaming_fixes_outside_support_restricted_renaming_subgroup_2 h_aeval_eq_20 ω fun hS => (Finset.mem_sdiff.1 hS).2 (Finset.mem_sdiff.2 ⟨n.2, hn⟩)

theorem centralizer_element_exists_in_restricted_renaming (S : Finset pair_index_type_entropy_decomposition_determinant) {g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant} (hg : g ∈ stab_u (submodule_family_from_aux (I ∩ I'))) :
    ∃ s : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant, s ∈ stab_u (submodule_family_from_aux I') ∧ (∀ h ∈ finset_membership_weight I I' S, s * h = h * s) ∧
      ∃ S', s * g * s⁻¹ ∈ finset_membership_weight I I' S' := by
  obtain ⟨T, hT⟩ := g.2
  obtain ⟨σ, size, involution_is_involutive_involution_properties, exists_independent_single_family, supp⟩ := exists_perm_disjoint_image (I \ I') (I' ∪ S ∪ T)
  obtain ⟨s, hs, -, homogeneous_component_preserved_under_move⟩ := size_preserving_perm_gives_renaming σ (fun n => congrArg (· + 2) (size n)) _ supp
  have h_disjoint_image : ∀ {B}, B ⊆ I' ∪ S ∪ T → Disjoint ((I \ I').image σ) B := fun hB =>
    exists_independent_single_family.mono_right (hB.trans Finset.subset_union_left)
  have step_bound_transfer : (⟨s, _, hs⟩ : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) ∈ stab_u (submodule_family_from_aux I') := renaming_preserves_disjoint_condition hs <|
    Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint,
      h_disjoint_image (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  refine ⟨⟨s, _, hs⟩, step_bound_transfer, fun h hh => Subtype.ext ?_, T.image σ, restricted_renaming_membership.2 ⟨?_, ?_⟩⟩
  · refine renaming_disjoint_commute hs (restricted_renaming_membership.1 hh).2 (Finset.disjoint_union_left.2 ⟨Finset.disjoint_sdiff, h_disjoint_image ?_⟩)
    exact Finset.sdiff_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  · have is_orthogonal_2 := subgroup_monotone_in_support (support_antitone_subset (Finset.inter_subset_right (s₁ := I))) step_bound_transfer
    exact mul_mem (mul_mem is_orthogonal_2 hg) (inv_mem is_orthogonal_2)
  · have disjoint_image_2 : Disjoint (T.image σ) (I \ I') := Finset.disjoint_left.2 fun n hn left_kernel_of_one_minus_eps => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hn
      have back : σ (σ t) = t := congrArg (fun τ : Equiv.Perm pair_index_type_entropy_decomposition_determinant => τ t) involution_is_involutive_involution_properties
      exact Finset.disjoint_left.1 (h_disjoint_image Finset.subset_union_right) (Finset.mem_image.2 ⟨_, left_kernel_of_one_minus_eps, back⟩) ht
    rw [Finset.sdiff_eq_self_of_disjoint disjoint_image_2]
    exact rename_conjugate hT (homogeneous_component_preserved_under_move T).1 (homogeneous_component_preserved_under_move T).2

end restricted_renaming_subgroup
end entropy_decomposition_determinant
