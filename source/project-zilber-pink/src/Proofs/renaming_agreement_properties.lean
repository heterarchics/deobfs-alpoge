module

public import Proofs.empty_module_18
@[expose] public section
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.kernel_distance_bounds
variable {Γ Δ : Type}
theorem agree_on_set_iff {I : Finset pair_index_type_entropy_decomposition_determinant} {ω ω' : saturation_set} : submodule_family_from_aux I ω ω' ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [submodule_family_from_aux, Setoid.ker_def, funext_iff, Subtype.forall]
theorem mask_eq_zero_iff {I : Finset pair_index_type_entropy_decomposition_determinant} {ω ω' : saturation_set} : identity_lift_in_equivalence_class I ω ω' ↔ ∀ n ∉ I, ω n = ω' n := by
  rw [identity_lift_in_equivalence_class, Setoid.ker_def, funext_iff, Subtype.forall]
theorem renaming_iff_fixed_and_preserves_agreement {g : Equiv.Perm saturation_set} {I : Finset pair_index_type_entropy_decomposition_determinant} : Renaming g I ↔
    (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n := by
  simp only [Renaming, mask_eq_zero_iff, agree_on_set_iff]
theorem group_action_composition_probabilistic_independence_bounds (g h : equiv_relabeling_as_monodromy_matrix) (Z : saturation_set → Γ) : loc_action (g * h) Z = loc_action g (loc_action h Z) := rfl
theorem rename_one_is_identity (Z : saturation_set → Γ) : loc_action 1 Z = Z := rfl
theorem inverse_action_cancellation (g : equiv_relabeling_as_monodromy_matrix) (Z : saturation_set → Γ) : loc_action g⁻¹ (loc_action g Z) = Z :=
  funext fun _ => by simp [loc_action, Equiv.Perm.inv_def]
theorem map_preserves_join_of_evals (g : equiv_relabeling_as_monodromy_matrix) (Z : saturation_set → Γ) (Z' : saturation_set → Δ) :
    loc_action g (pair_height_add Z Z') = pair_height_add (loc_action g Z) (loc_action g Z') := rfl
theorem rename_invariant_implies_equal {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z Z') {g : equiv_relabeling_as_monodromy_matrix}
    (hg : loc_action g Z' = Z') : loc_action g Z = Z := funext fun _ => one_point_weighted_sum_probabilistic_independence_bounds _ _ (congrFun hg _)
theorem depends_on_implies_membership {Z : saturation_set → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (one_point_weighted_sum_probabilistic_independence_bounds : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) :
    measurable_wrt Z (coordinate_projection_probabilistic_independence_bounds I) := fun _ _ hω => one_point_weighted_sum_probabilistic_independence_bounds fun n hn => congrFun hω ⟨n, hn⟩
theorem depends_on_projection (I : Finset pair_index_type_entropy_decomposition_determinant) : DependsOn (coordinate_projection_probabilistic_independence_bounds I) (I : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ h => funext fun n => h n n.2
theorem independent_preserves_dependence {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z Z') {I : Set pair_index_type_entropy_decomposition_determinant}
    (h : DependsOn Z' I) : DependsOn Z I := fun _ _ hω => one_point_weighted_sum_probabilistic_independence_bounds _ _ (h hω)
theorem span_depends_on {Z : saturation_set → Γ} {Z' : saturation_set → Δ} {I I' : Finset pair_index_type_entropy_decomposition_determinant}
    (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) (h' : DependsOn Z' (I' : Set pair_index_type_entropy_decomposition_determinant)) :
    DependsOn (pair_height_add Z Z') ((I ∪ I' : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ hω => Prod.ext (h fun n hn => hω n (by simp [hn])) (h' fun n hn => hω n (by simp [hn]))
theorem disjoint_renamings_commute_restricted_renaming_subgroup {g h : equiv_relabeling_as_monodromy_matrix} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g.1 I)
    (hh : Renaming h.1 I') (hd : Disjoint I I') : g * h = h * g := by
  rw [renaming_iff_fixed_and_preserves_agreement] at hg hh
  refine Subtype.ext (Equiv.ext fun ω => funext fun n => ?_)
  simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
  by_cases hn : n ∈ I
  · rw [hh.1 _ n (Finset.disjoint_left.1 hd hn)]
    exact hg.2 _ _ (fun m hm => hh.1 ω m (Finset.disjoint_left.1 hd hm)) n hn
  by_cases hn' : n ∈ I'
  · rw [hg.1 _ n hn]
    exact hh.2 _ _ (fun m hm => (hg.1 ω m (Finset.disjoint_right.1 hd hm)).symm) n hn'
  rw [hg.1 _ n hn, hh.1 _ n hn', hh.1 _ n hn', hg.1 _ n hn]
def equivariant_pair_renaming_fixed_point_projection (Y Y' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) (g : equiv_relabeling_as_monodromy_matrix) : Prop :=
  (∀ ω, Y (g.1 ω) ω) ∧ ∀ ω ω', Y' ω ω' → Y' (g.1 ω) (g.1 ω')
theorem equivariant_pair_iff_disjoint_renaming_renaming_fixed_point_projection_3 {I : Finset pair_index_type_entropy_decomposition_determinant} {g : equiv_relabeling_as_monodromy_matrix} :
    equivariant_pair_renaming_fixed_point_projection (submodule_family_from_aux I) (identity_lift_in_equivalence_class I) g ↔ ∃ I', Renaming g.1 I' ∧ Disjoint I I' := by
  simp only [equivariant_pair_renaming_fixed_point_projection, agree_on_set_iff, mask_eq_zero_iff]
  refine ⟨fun ⟨hfix, hoff⟩ => ?_, fun ⟨I', hg, hI⟩ => ?_⟩
  · obtain ⟨J, left_kernel_of_one_minus_eps⟩ := g.2; rw [renaming_iff_fixed_and_preserves_agreement] at left_kernel_of_one_minus_eps
    refine ⟨J \ I, renaming_iff_fixed_and_preserves_agreement.2 ⟨fun ω n hn => ?_, fun ω ω' h n hn => ?_⟩, Finset.disjoint_sdiff⟩
    · by_cases hnI : n ∈ I
      exacts [hfix ω n hnI, left_kernel_of_one_minus_eps.1 ω n fun disjoint_not_mem => hn (Finset.mem_sdiff.2 ⟨disjoint_not_mem, hnI⟩)]
    obtain ⟨disjoint_not_mem, hnI⟩ := Finset.mem_sdiff.1 hn
    let ν : saturation_set := fun m => if m ∈ I then ω m else ω' m
    rw [← left_kernel_of_one_minus_eps.2 ν ω (fun m hm => ?_) n disjoint_not_mem]
    · exact hoff ν ω' (fun m hm => by simp [ν, hm]) n hnI
    simp only [ν]; split_ifs with h_def_5
    exacts [rfl, (h m (Finset.mem_sdiff.2 ⟨hm, h_def_5⟩)).symm]
  rw [renaming_iff_fixed_and_preserves_agreement] at hg
  refine ⟨fun ω n hn => hg.1 ω n (Finset.disjoint_left.1 hI hn), fun ω ω' h n hn => ?_⟩
  by_cases hn' : n ∈ I'
  · exact hg.2 ω ω' (fun m hm => h m (Finset.disjoint_right.1 hI hm)) n hn'
  simpa [hg.1 ω n hn', hg.1 ω' n hn'] using h n hn
private theorem move_iff_symm_apply {Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} {k : Equiv.Perm saturation_set} {a b : saturation_set} :
    Y.move k a b ↔ Y (k.symm a) (k.symm b) := Iff.rfl
theorem equivariant_pair_conjugation {Y Y' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (k g : equiv_relabeling_as_monodromy_matrix) :
    equivariant_pair_renaming_fixed_point_projection (Y.move k.1) (Y'.move k.1) g ↔ equivariant_pair_renaming_fixed_point_projection Y Y' (k⁻¹ * g * k) := by
  simp only [equivariant_pair_renaming_fixed_point_projection, move_iff_symm_apply, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun ω => by simpa using h1 (k.1 ω), fun ω ω' h => by
      simpa using h2 (k.1 ω) (k.1 ω') (by simpa using h)⟩,
    fun ⟨h1, h2⟩ => ⟨fun ω => by simpa using h1 (k.1⁻¹ ω), fun ω ω' h => by simpa using h2 _ _ h⟩⟩
theorem conjugate_renaming {σ g : equiv_relabeling_as_monodromy_matrix} {τ : ℕ → Equiv.Perm ℕ} (hσ : σ.1 = perm_of_family_perms τ) {I' I'' : Finset pair_index_type_entropy_decomposition_determinant}
    (hI : ∀ n, n ∈ I'' ↔ apply_perm_at_index τ n ∈ I') (hg : Renaming g.1 I') :
    Renaming (σ⁻¹ * g * σ).1 I'' := by
  rw [renaming_iff_fixed_and_preserves_agreement] at hg ⊢
  have hc : ∀ (ω : saturation_set) n, (σ⁻¹ * g * σ).1 ω n = g.1 (perm_of_family_perms τ ω) (apply_perm_at_index τ n) := fun ω n => by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, hσ]; rfl
  have hb : ∀ (ω : saturation_set) n, perm_of_family_perms τ ω (apply_perm_at_index τ n) = ω n := fun ω n =>
    show ω (n.1, (τ n.1).symm (τ n.1 n.2)) = ω n by rw [Equiv.symm_apply_apply]; rfl
  refine ⟨fun ω n hn => by rw [hc, hg.1 _ _ fun h' => hn ((hI n).2 h'), hb], fun ω ω' h n hn => ?_⟩
  rw [hc, hc]; refine hg.2 _ _ (fun m hm => ?_) _ ((hI n).1 hn)
  obtain ⟨m₀, rfl⟩ : ∃ m₀, apply_perm_at_index τ m₀ = m :=
    ⟨(m.1, (τ m.1).symm m.2), Prod.ext rfl (Equiv.apply_symm_apply _ _)⟩
  rw [hb, hb]; exact h m₀ ((hI m₀).2 hm)
theorem renaming_conjugate_disjoint_existence {σ g : equiv_relabeling_as_monodromy_matrix} {J J' : Finset pair_index_type_entropy_decomposition_determinant} (hσ : related_by_perm_on_finset σ J J') {I' : Finset pair_index_type_entropy_decomposition_determinant}
    (hg : Renaming g.1 I') :
    ∃ I'', Renaming (σ⁻¹ * g * σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A, Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'' := by
  obtain ⟨τ, hστ, hinv, left_kernel_of_one_minus_eps, hfix⟩ := hσ
  have hI : ∀ n, n ∈ I'.image (apply_perm_at_index τ) ↔ apply_perm_at_index τ n ∈ I' := fun n =>
    ⟨fun hn => by obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn; rwa [hinv],
      fun hn => Finset.mem_image.2 ⟨_, hn, hinv n⟩⟩
  refine ⟨_, conjugate_renaming hστ hI hg, fun hd => Finset.disjoint_left.2 fun n hn disjoint_not_mem =>
      Finset.disjoint_left.1 hd ((hI n).1 hn) (left_kernel_of_one_minus_eps ▸ Finset.mem_image_of_mem _ disjoint_not_mem),
    fun A hA hAI => Finset.disjoint_left.2 fun n hnA hn => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.notMem_union.1 (Finset.disjoint_left.1 hA hnA)
  exact Finset.disjoint_left.1 hAI hnA (by simpa [hfix n h1 h2] using (hI n).1 hn)
end entropy_decomposition_determinant.probabilistic_independence_bounds.kernel_distance_bounds
