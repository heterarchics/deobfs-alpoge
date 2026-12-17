module

public import Proofs.renaming_subgroup

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant
namespace restricted_renaming_subgroup

private theorem agreement_on_finset_implies_relation {I : Finset pair_index_type_entropy_decomposition_determinant} {ω ω' : coordinate_function_space pair_index_type_entropy_decomposition_determinant} (h : ∀ n ∈ I, ω n = ω' n) :
    submodule_family_from_aux I ω ω' := funext fun n => h n n.2

theorem renaming_fixes_outside_support_restricted_renaming_subgroup_3 {g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} {S : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g S)
    (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) {n : pair_index_type_entropy_decomposition_determinant} (hn : n ∉ S) : g ω n = ω n :=
  congrFun (hg.1 ω) ⟨n, hn⟩

theorem renaming_agrees_off_support {g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} {S I : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g S)
    (hd : Disjoint S I) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) : submodule_family_from_aux I (g ω) ω :=
  agreement_on_finset_implies_relation fun _ hn => renaming_fixes_outside_support_restricted_renaming_subgroup_3 hg ω (Finset.disjoint_right.1 hd hn)

private theorem disjoint_renamings_commute_pointwise {g h : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} {S T : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) {n : pair_index_type_entropy_decomposition_determinant} (hn : n ∉ T) :
    g (h ω) n = h (g ω) n := by
  by_cases hS : n ∈ S
  · exact (congrFun (hg.2 _ _ (renaming_agrees_off_support hh hd.symm ω)) ⟨n, hS⟩).trans
      (renaming_fixes_outside_support_restricted_renaming_subgroup_3 hh _ hn).symm
  · simp [renaming_fixes_outside_support_restricted_renaming_subgroup_3 hg _ hS, renaming_fixes_outside_support_restricted_renaming_subgroup_3 hh _ hn]

theorem disjoint_renamings_commute_restricted_renaming_subgroup {g h : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} {S T : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  refine Equiv.ext fun ω => funext fun n => ?_
  by_cases hn : n ∈ T
  · exact (disjoint_renamings_commute_pointwise hh hg hd.symm ω (Finset.disjoint_right.1 hd hn)).symm
  · exact disjoint_renamings_commute_pointwise hg hh hd ω hn

theorem conjugate_renaming {s g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} {T T' : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g T)
    (h_move_eq_2 : (submodule_family_from_aux T).move s = submodule_family_from_aux T') (hoff : (identity_lift_in_equivalence_class T).move s = identity_lift_in_equivalence_class T') :
    Renaming (s * g * s⁻¹) T' := by
  rw [Renaming, ← h_move_eq_2, ← hoff]
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · have := hg.1 (s⁻¹ ω)
    rwa [← s.symm_apply_apply (g _)] at this
  · have := hg.2 _ _ e
    rwa [← s.symm_apply_apply (g (s.symm ω)), ← s.symm_apply_apply (g (s.symm ω'))] at this

theorem subset_reverses_order {I J : Finset pair_index_type_entropy_decomposition_determinant} (h : I ⊆ J) : submodule_family_from_aux J ≤ submodule_family_from_aux I :=
  fun _ _ hab => agreement_on_finset_implies_relation fun n hn => congrFun hab ⟨n, h hn⟩

theorem monotone_restricted_renaming_subgroup_2 {Z Z' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (h : Z ≤ Z') : lift_matrix_invariance Z ≤ lift_matrix_invariance Z' :=
  fun _ hg ω => h (hg ω)

variable (I I' : Finset pair_index_type_entropy_decomposition_determinant)

def valuation_comap_le (S : Finset pair_index_type_entropy_decomposition_determinant) : Subgroup (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) :=
  lift_matrix_invariance (submodule_family_from_aux (I ∩ I')) ⊓ (renaming_subgroup (S \ (I \ I'))).subgroupOf (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)

variable {I I'}

theorem membership_characterization_restricted_renaming_subgroup {S : Finset pair_index_type_entropy_decomposition_determinant} {g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant} :
    g ∈ valuation_comap_le I I' S ↔ g ∈ lift_matrix_invariance (submodule_family_from_aux (I ∩ I')) ∧ Renaming g.1 (S \ (I \ I')) :=
  Iff.rfl

theorem monotone_restricted_renaming_subgroup_3 : Monotone (valuation_comap_le I I') := fun _ _ hST _ hg =>
  membership_characterization_restricted_renaming_subgroup.2 ⟨(membership_characterization_restricted_renaming_subgroup.1 hg).1,
    (membership_characterization_restricted_renaming_subgroup.1 hg).2.mono (Finset.sdiff_subset_sdiff hST subset_rfl)⟩

theorem bounded_by_restricted_renaming_subgroup (S : Finset pair_index_type_entropy_decomposition_determinant) : valuation_comap_le I I' S ≤ lift_matrix_invariance (submodule_family_from_aux I) := by
  intro g hg ω
  obtain ⟨h₁, h₂⟩ := membership_characterization_restricted_renaming_subgroup.1 hg
  refine agreement_on_finset_implies_relation fun n hn => ?_
  by_cases hn' : n ∈ I'
  · exact congrFun (h₁ ω) ⟨n, Finset.mem_inter.2 ⟨hn, hn'⟩⟩
  · exact renaming_fixes_outside_support_restricted_renaming_subgroup_3 h₂ ω (by simp [hn, hn'])

theorem existence_of_commuting_conjugator (S : Finset pair_index_type_entropy_decomposition_determinant) {g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant} (hg : g ∈ lift_matrix_invariance (submodule_family_from_aux (I ∩ I'))) :
    ∃ s : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant, s ∈ lift_matrix_invariance (submodule_family_from_aux I') ∧ (∀ h ∈ valuation_comap_le I I' S, s * h = h * s) ∧
      ∃ S', s * g * s⁻¹ ∈ valuation_comap_le I I' S' := by
  obtain ⟨B, hB⟩ := g.2
  obtain ⟨σ, hsize, hinv, hdisj, hfix⟩ := v_exists_g_symmetry (I \ I') (I ∪ I' ∪ S ∪ B)
  obtain ⟨t, ht, -, homogeneous_component_preserved_under_move⟩ :=
    size_preserving_perm_gives_renaming σ (fun n => congrArg (· + 2) (hsize n)) _ hfix
  have hI' : Disjoint (I \ I' ∪ (I \ I').image σ) I' :=
    Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, hdisj.mono_right fun x hx => by simp [hx]⟩
  let s : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant := ⟨t, ⟨_, ht⟩⟩
  have hs : s ∈ lift_matrix_invariance (submodule_family_from_aux (I ∩ I')) :=
    fun ω => renaming_agrees_off_support ht (hI'.mono_right Finset.inter_subset_right) ω
  refine ⟨s, fun ω => renaming_agrees_off_support ht hI' ω, fun h hh => Subtype.ext ?_, B.image σ, ?_⟩
  · refine disjoint_renamings_commute_restricted_renaming_subgroup ht (membership_characterization_restricted_renaming_subgroup.1 hh).2
      (Finset.disjoint_union_left.2 ⟨Finset.disjoint_sdiff, hdisj.mono_right fun x hx => ?_⟩)
    simp [(Finset.mem_sdiff.1 hx).1]
  · refine membership_characterization_restricted_renaming_subgroup.2 ⟨mul_mem (mul_mem hs hg) (inv_mem hs), ?_⟩
    refine (conjugate_renaming hB (homogeneous_component_preserved_under_move B).1 (homogeneous_component_preserved_under_move B).2).mono
      fun x hx => Finset.mem_sdiff.2 ⟨hx, fun left_kernel_of_one_minus_eps => ?_⟩
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    have back : σ (σ n) = n := by rw [← Equiv.Perm.mul_apply, hinv, Equiv.Perm.one_apply]
    exact Finset.disjoint_left.1 hdisj (back ▸ Finset.mem_image_of_mem σ left_kernel_of_one_minus_eps) (by simp [hn])

end restricted_renaming_subgroup
end entropy_decomposition_determinant
