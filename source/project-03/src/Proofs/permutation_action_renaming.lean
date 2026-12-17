module

public import Proofs.empty_module_30

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.kernel_distance_bounds

variable {Γ Δ : Type}

theorem agrees_on_finset_iff {I : Finset pair_index_type_entropy_decomposition_determinant} {ω ω' : product_finite_type} : setoid_ker_on_subset I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩

theorem agree_off_iff {I : Finset pair_index_type_entropy_decomposition_determinant} {ω ω' : product_finite_type} : sqrt_2 I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩

theorem renaming_iff_characterization {g : Equiv.Perm product_finite_type} {I : Finset pair_index_type_entropy_decomposition_determinant} : Renaming g I ↔
    (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n := by
  simp only [Renaming, agrees_on_finset_iff, agree_off_iff]

theorem rename_mul (g h : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : loc_rename (g * h) Z = loc_rename g (loc_rename h Z) := rfl

theorem action_one_id (Z : product_finite_type → Γ) : loc_rename 1 Z = Z := rfl

theorem action_inv_cancel (g : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : loc_rename g⁻¹ (loc_rename g Z) = Z := by
  rw [← rename_mul, inv_mul_cancel, action_one_id]

theorem action_pair_compat (g : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : loc_rename g (computable_pair_computable_function_closure_5_2 Z Z') = computable_pair_computable_function_closure_5_2 (loc_rename g Z) (loc_rename g Z') := rfl

theorem fixing_Z_implies_fixing_E {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (morphism_evaluation_at_points : measurable_wrt Z Z') {g : equiv_relabeling_as_monodromy_matrix} (hg : loc_rename g Z' = Z') :
    loc_rename g Z = Z := funext fun ω => morphism_evaluation_at_points _ _ (congrFun hg ω)

theorem depends_on_subset {Z : product_finite_type → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (morphism_evaluation_at_points : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) : measurable_wrt Z (coordinate_projection_probabilistic_independence_bounds I) :=
  fun _ _ h => morphism_evaluation_at_points fun n hn => congrFun h ⟨n, hn⟩

theorem reindex_depends_on (I : Finset pair_index_type_entropy_decomposition_determinant) : DependsOn (coordinate_projection_probabilistic_independence_bounds I) (I : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ h => funext fun n => h n.1 n.2

theorem depends_on_transfer_renaming_fixed_point_projection {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (morphism_evaluation_at_points : measurable_wrt Z Z') {I : Set pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z' I) :
    DependsOn Z I := fun _ _ e => morphism_evaluation_at_points _ _ (h e)

theorem depends_on_pair_union {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant))
    (h' : DependsOn Z' (I' : Set pair_index_type_entropy_decomposition_determinant)) : DependsOn (computable_pair_computable_function_closure_5_2 Z Z') ((I ∪ I' : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [Finset.mem_coe.1 hn]))
    (h' fun n hn => e n (by simp [Finset.mem_coe.1 hn]))

theorem renaming_disjoint_commute {g h : equiv_relabeling_as_monodromy_matrix} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g.1 I) (hh : Renaming h.1 I')
    (hd : Disjoint I I') : g * h = h * g := by
  obtain ⟨g₁, g₂⟩ := renaming_iff_characterization.1 hg
  obtain ⟨h₁, h₂⟩ := renaming_iff_characterization.1 hh
  refine Subtype.ext (Equiv.ext fun ω => funext fun n => ?_)
  change g.1 (h.1 ω) n = h.1 (g.1 ω) n
  by_cases hn : n ∈ I
  · rw [h₁ _ n (Finset.disjoint_left.1 hd hn)]
    exact g₂ _ _ (fun m hm => h₁ _ m (Finset.disjoint_left.1 hd hm)) n hn
  · rw [g₁ _ n hn]
    by_cases hn' : n ∈ I'
    · exact (h₂ _ _ (fun m hm => g₁ _ m (Finset.disjoint_right.1 hd hm)) n hn').symm
    · rw [h₁ _ n hn', h₁ _ n hn', g₁ _ n hn]

def equivariant_pair_def (Y Y' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) (g : equiv_relabeling_as_monodromy_matrix) : Prop :=
  (∀ ω, Y (g.1 ω) ω) ∧ ∀ ω ω', Y' ω ω' → Y' (g.1 ω) (g.1 ω')

theorem equivariant_pair_iff_disjoint_renaming_renaming_fixed_point_projection_2 {I : Finset pair_index_type_entropy_decomposition_determinant} {g : equiv_relabeling_as_monodromy_matrix} :
    equivariant_pair_def (setoid_ker_on_subset I) (sqrt_2 I) g ↔ ∃ I', Renaming g.1 I' ∧ Disjoint I I' := by
  simp only [equivariant_pair_def, agrees_on_finset_iff, agree_off_iff]
  constructor
  · rintro ⟨k₁, k₂⟩
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := g.2
    obtain ⟨g₁, g₂⟩ := renaming_iff_characterization.1 left_kernel_of_one_minus_eps
    refine ⟨J \ I, renaming_iff_characterization.2 ⟨fun ω n hn => ?_, fun ω ω' e n hn => ?_⟩, Finset.disjoint_sdiff⟩
    · by_cases hI : n ∈ I
      · exact k₁ ω n hI
      · exact g₁ ω n fun hJ' => hn (Finset.mem_sdiff.2 ⟨hJ', hI⟩)
    · obtain ⟨disjoint_not_mem, hnI⟩ := Finset.mem_sdiff.1 hn
      let ω₁ : product_finite_type := fun m => if m ∈ I then ω' m else ω m
      have e₁ : g.1 ω n = g.1 ω₁ n := k₂ ω ω₁ (fun m hm => by simp [ω₁, hm]) n hnI
      have e₂ : g.1 ω₁ n = g.1 ω' n := g₂ ω₁ ω' (fun m hm => by
        by_cases hI : m ∈ I
        · simp [ω₁, hI]
        · simpa [ω₁, hI] using e m (Finset.mem_sdiff.2 ⟨hm, hI⟩)) n disjoint_not_mem
      exact e₁.trans e₂
  · rintro ⟨I', hI', hd⟩
    obtain ⟨g₁, g₂⟩ := renaming_iff_characterization.1 hI'
    refine ⟨fun ω n hn => g₁ ω n (Finset.disjoint_left.1 hd hn), fun ω ω' e n hn => ?_⟩
    by_cases hn' : n ∈ I'
    · exact g₂ ω ω' (fun m hm => e m (Finset.disjoint_right.1 hd hm)) n hn'
    · rw [g₁ ω n hn', g₁ ω' n hn', e n hn]

theorem equivariant_pair_move_conjugation {Y Y' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} (k g : equiv_relabeling_as_monodromy_matrix) :
    equivariant_pair_def (Y.move k.1) (Y'.move k.1) g ↔ equivariant_pair_def Y Y' (k⁻¹ * g * k) := by
  constructor
  · rintro ⟨k₁, k₂⟩
    refine ⟨fun ω => ?_, fun ω ω' e => k₂ (k.1 ω) (k.1 ω') ?_⟩
    · have : Y (k.1.symm (g.1 (k.1 ω))) (k.1.symm (k.1 ω)) := k₁ (k.1 ω)
      rwa [Equiv.symm_apply_apply] at this
    · change Y' (k.1.symm (k.1 ω)) (k.1.symm (k.1 ω'))
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rintro ⟨k₁, k₂⟩
    refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
    · have : Y (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm ω) := k₁ (k.1.symm ω)
      rwa [Equiv.apply_symm_apply] at this
    · have : Y' (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm (g.1 (k.1 (k.1.symm ω')))) := k₂ _ _ e
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

theorem rename_conjugate {σ g : equiv_relabeling_as_monodromy_matrix} {τ : ℕ → Equiv.Perm ℕ} (hσ : σ.1 = perm_of_family_perms τ) {I' I'' : Finset pair_index_type_entropy_decomposition_determinant}
    (hI : ∀ n, n ∈ I'' ↔ apply_perm_at_index τ n ∈ I') (hg : Renaming g.1 I') : Renaming (σ⁻¹ * g * σ).1 I'' := by
  obtain ⟨g₁, g₂⟩ := renaming_iff_characterization.1 hg
  have val : ∀ ω n, (σ⁻¹ * g * σ).1 ω n = g.1 (perm_of_family_perms τ ω) (apply_perm_at_index τ n) := fun ω n => by
    change σ.1.symm (g.1 (σ.1 ω)) n = _
    rw [hσ]; rfl
  refine renaming_iff_characterization.2 ⟨fun ω n hn => ?_, fun ω ω' e n hn => ?_⟩
  · rw [val, g₁ _ _ (mt (hI n).2 hn)]
    exact congrFun ((perm_of_family_perms τ).symm_apply_apply ω) n
  · rw [val, val]
    refine g₂ _ _ (fun m hm => e (m.1, (τ m.1).symm m.2) ((hI _).2 ?_)) _ ((hI n).1 hn)
    have back : apply_perm_at_index τ (m.1, (τ m.1).symm m.2) = m := Prod.ext rfl ((τ m.1).apply_symm_apply m.2)
    exact back.symm ▸ hm

theorem renaming_conjugation_disjointness {σ g : equiv_relabeling_as_monodromy_matrix} {J J' : Finset pair_index_type_entropy_decomposition_determinant} (hσ : related_by_perm_on_finset σ J J') {I' : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g.1 I') :
    ∃ I'', Renaming (σ⁻¹ * g * σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A, Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'' := by
  obtain ⟨τ, hτ, inv, im, out⟩ := hσ
  have mem : ∀ n, n ∈ I'.image (apply_perm_at_index τ) ↔ apply_perm_at_index τ n ∈ I' := fun n => by
    rw [Finset.mem_image]
    exact ⟨fun ⟨m, hm, e⟩ => by rwa [← e, inv], fun h => ⟨_, h, inv n⟩⟩
  refine ⟨_, rename_conjugate hτ mem hg, fun hd => ?_, fun A hA hd => ?_⟩
  · refine Finset.disjoint_left.2 fun n hn left_kernel_of_one_minus_eps => Finset.disjoint_left.1 hd ((mem n).1 hn) ?_
    exact im ▸ Finset.mem_image_of_mem _ left_kernel_of_one_minus_eps
  · refine Finset.disjoint_left.2 fun n hn hn' => Finset.disjoint_left.1 hd hn ?_
    have left_kernel_of_one_minus_eps := Finset.notMem_union.1 (Finset.disjoint_left.1 hA hn)
    exact out n left_kernel_of_one_minus_eps.1 left_kernel_of_one_minus_eps.2 ▸ (mem n).1 hn'

end entropy_decomposition_determinant.probabilistic_independence_bounds.kernel_distance_bounds
