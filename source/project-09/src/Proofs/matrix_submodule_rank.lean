module

public import Proofs.ultrafilter_limit_submodules
public import Proofs.good_pair_structure
public import Proofs.lattice_valuation_preservation
public import Proofs.indicator_matrix_submodule
public import Proofs.isometric_lattice_embedding

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

section Sums
variable {K : Type} [Field K] {M N P : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev matrix_sub_image (t : Matrix κ ι K) (A : ι → M.Sub Unit) : M.Sub κ := ⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun k => t k i) (A i)

omit [Fintype ι] in
theorem rank_monotone_under_comap (c : finite_strict_complete_distance.submodule_morphism M N) (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    finite_strict_complete_distance.log_cubed_bound (matrix_sub_image t fun i => c.full_step_window_sub Unit (A i)) ≤ finite_strict_complete_distance.log_cubed_bound (matrix_sub_image t A) := by
  rw [← c.length_preserved_by_graded κ]
  exact finite_strict_complete_distance.val_strictMono_2.monotone (iSup_le fun i => (c.map_le _ _).trans ((c.full_step_window_sub κ).mono (le_iSup_of_le i le_rfl)))

omit [Fintype ι] in
theorem rank_invariant_under_submatrix_probabilistic_independence_bounds_2 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (r : κ' ≃ κ) (s : ι' ≃ ι) (t : Matrix κ ι K)
    (A : ι → M.Sub Unit) : finite_strict_complete_distance.log_cubed_bound (matrix_sub_image (t.submatrix r s) (A ∘ s)) = finite_strict_complete_distance.log_cubed_bound (matrix_sub_image t A) := by
  classical
  have ker : matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (indicator_matrix_entropy_decomposition_determinant_2 K r) (⊥ : M.Sub κ') = ⊥ :=
    matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_bot_eq_bot (s := indicator_matrix_entropy_decomposition_determinant_2 K r.symm) (by ext i j; simp [indicator_matrix_mul_submatrix_entropy_decomposition_determinant_2, indicator_matrix_entropy_decomposition_determinant_2, Matrix.one_apply, eq_comm])
  rw [finite_strict_complete_distance.entropy_map_add_comap (indicator_matrix_entropy_decomposition_determinant_2 K r) (matrix_sub_image t A), ker, inf_bot_eq, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, add_zero]
  congr 1
  rw [matrix_sub_image, matrix_sub_image, ← s.iSup_comp, ← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup,
    Finset.apply_sup_eq_sup_comp (matroid_structure_entropy_decomposition_determinant_2.Sub.map (indicator_matrix_entropy_decomposition_determinant_2 K r)) (matroid_structure_entropy_decomposition_determinant_2.Sub.map_sup_2 _) (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3 _)]
  refine congrArg _ (funext fun i => ?_)
  rw [Function.comp_apply, Function.comp_apply, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mul_vec]
  congr 1
  funext k
  simp [indicator_matrix_entropy_decomposition_determinant_2, Matrix.mulVec, dotProduct]

theorem hom_agrees_on_generated_submodules (c : finite_strict_complete_distance.submodule_morphism M N) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ ι [Fintype ι] (A : M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app ι A) = finite_strict_complete_distance.log_cubed_bound A) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, φ.app Unit U = c.full_step_window_sub Unit U) {A : M.Sub κ} (hA : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 κ A) : φ.app κ A = c.full_step_window_sub κ A := by
  have of_le : ∀ {ι} [Fintype ι] {A : M.Sub ι}, φ.app ι A ≤ c.full_step_window_sub ι A → φ.app ι A = c.full_step_window_sub ι A :=
    fun h => valued_lattice.val_antisymm (L := N.Sub _) h ((c.length_preserved_by_graded _ _).trans (hφ _ _).symm).le
  have is_reduction_of_one : ∀ {ι} [Fintype ι] {A : M.Sub ι}, c.full_step_window_sub ι A ≤ φ.app ι A → φ.app ι A = c.full_step_window_sub ι A :=
    fun h => (valued_lattice.val_antisymm (L := N.Sub _) h ((hφ _ _).trans (c.length_preserved_by_graded _ _).symm).le).symm
  induction hA with
  | gen hU => exact h _ hU
  | bot => exact of_le (by rw [φ.hom_map_bot_hom_submodule_lattice_action_2]; exact bot_le)
  | inf _ _ x y => exact is_reduction_of_one (by rw [φ.hom_map_inf_hom_submodule_lattice_action_2, x, y]; exact (c.full_step_window_sub _).mono.map_inf_le _ _)
  | sup _ _ x y => exact of_le (by rw [φ.hom_map_sup_hom_submodule_lattice_action_2, x, y]; exact (c.full_step_window_sub _).mono.le_map_sup _ _)
  | map t _ x => exact of_le (by rw [φ.graded_component_homomorphism_compat, x]; exact c.map_le t _)
  | comap t _ x => exact is_reduction_of_one (by rw [φ.reindex_t_app, x]; exact c.le_comap t _)

theorem exists_hom_extending_rank_preserver (c : finite_strict_complete_distance.submodule_morphism M N) {𝒰 : Set (M.Sub Unit)} (top : ⊤ ∈ 𝒰)
    (hgen : ∀ κ [Fintype κ], M.approximable_set_matroid_filtration_valuation 𝒰 κ = Set.univ)
    (h : ∀ (m n : ℕ) (t : Matrix (Fin m) (Fin n) K) (A : Fin n → M.Sub Unit), (∀ i, A i ∈ 𝒰) →
      finite_strict_complete_distance.log_cubed_bound (matrix_sub_image t fun i => c.full_step_window_sub Unit (A i)) = finite_strict_complete_distance.log_cubed_bound (matrix_sub_image t A)) :
    ∃ φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2, ∀ κ [Fintype κ] (A : M.Sub κ), φ.app κ A = c.full_step_window_sub κ A := by
  let U : Option 𝒰 → M.Sub Unit := fun x => x.elim ⊤ Subtype.val
  have hU : Set.range U = 𝒰 := Set.Subset.antisymm
    (Set.range_subset_iff.2 fun x => by cases x with | none => exact top | some x => exact x.2)
    fun A hA => ⟨some ⟨A, hA⟩, rfl⟩
  obtain ⟨φ, hφ, log_cubed_bound⟩ := finite_strict_complete_distance.ultraproduct_hom_extension M N U (fun x => c.full_step_window_sub Unit (U x)) rfl (c.map_top_is_top Unit)
    (by rw [hU]; exact hgen) fun {ι κ} _ _ x t => by
      rw [← rank_invariant_under_submatrix_probabilistic_independence_bounds_2 (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t,
        ← rank_invariant_under_submatrix_probabilistic_independence_bounds_2 (Fintype.equivFin κ).symm (Fintype.equivFin ι).symm t]
      exact (h _ _ _ _ fun i => hU ▸ Set.mem_range_self _).symm
  refine ⟨φ, fun κ _ => valued_lattice.nonexpansive_agreement_on_dense_set (L := M.Sub κ) (L' := N.Sub κ) (s := {A | matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 κ A})
    (fun A => (hgen κ).ge (Set.mem_univ A)) (fun A B => (finite_strict_complete_distance.lattice_meet_preserved φ (log_cubed_bound κ) A B).le)
    (valued_lattice.sub_map_distance_le (c.full_step_window_sub κ).mono (c.length_preserved_by_graded κ)) fun A hA => hom_agrees_on_generated_submodules c φ log_cubed_bound (fun V hV => ?_) hA⟩
  exact hφ (some ⟨V, hV⟩)

abbrev matrix_submodule_data (M : finite_strict_complete_distance.{0} K) : Type := Σ m n : ℕ, Matrix (Fin m) (Fin n) K × (Fin n → M.Sub Unit)
def rank_of_matrix_submodule_data (d : finite_strict_complete_distance.submodule_morphism M N) (q : matrix_submodule_data M) : ℝ := finite_strict_complete_distance.log_cubed_bound (matrix_sub_image q.2.2.1 fun i => d.full_step_window_sub Unit (q.2.2.2 i))

variable {I : Type} {𝒰 : Ultrafilter I} {N' : I → finite_strict_complete_distance.{0} K} {Ω : finite_strict_complete_distance.{0} K} (U : ultrafilter_limit_structure_probabilistic_independence_bounds_2 𝒰 N' Ω)
theorem ultrafilter_limit_structure_probabilistic_independence_bounds_2.cls_commutes_with_matrix_sub (t : Matrix κ ι K) (A : ι → ∀ i, (N' i).Sub Unit) :
    U.cls κ (fun i => matrix_sub_image t fun k => A k i) = matrix_sub_image t fun k => U.cls Unit (A k) := by
  have bot : U.cls κ ⊥ = ⊥ := by
    have := U.ultralimit_map_commutes_with_matrix_map (0 : Matrix κ κ K) ⊥
    simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_zero] at this
    exact this
  have := Finset.apply_sup_eq_sup_comp (s := Finset.univ) (f := fun k i => matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun l => t l k) (A k i))
    (U.cls κ) (U.lattice_hom_map_sup κ) bot
  rw [Finset.sup_univ_eq_iSup, Finset.sup_univ_eq_iSup] at this
  refine (congrArg _ (funext fun i => (iSup_apply ..).symm)).trans (this.trans ?_)
  exact iSup_congr fun k => U.ultralimit_map_commutes_with_matrix_map _ _
end Sums

variable {K : Type} [Field K] {G : Type} [Group G]

theorem ultrafilter_limit_exists_probabilistic_independence_bounds_2 (O : equivariant_module K G) {I : Type} (𝒰 : Ultrafilter I) (O' : I → equivariant_module K G)
    (d : ∀ i, equivariant_matroid_morphism O.a (O' i).a) : ∃ (Ω : equivariant_module K G) (D : equivariant_matroid_morphism O.a Ω.a),
      (∀ x x', (∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((d i).to_module_map x) ((d i).to_module_map x')) → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (D.to_module_map x) (D.to_module_map x')) ∧
      ∀ q, Tendsto (fun i => rank_of_matrix_submodule_data (d i).tosubmodule_morphism q) 𝒰 (𝓝 (rank_of_matrix_submodule_data D.tosubmodule_morphism q)) := by
  have one := fun i => (O' i).one
  obtain ⟨Ω, ⟨U⟩⟩ := existence_of_ultrafilter_limit 𝒰 (fun i => (O' i).M) one
  obtain ⟨a, ha⟩ := U.exists_action_lift one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O' i).a.comp (Subgroup.subtype ⊤)
  obtain ⟨D, full_step_window_sub, to_module_map⟩ := U.morphism_preserves_relation one Set.univ univ_mem fun i _ => (d i).tosubmodule_morphism
  have full_step_window_eq : ∀ κ [Fintype κ] S, D.full_step_window_sub κ S = U.cls κ fun i => (d i).full_step_window_sub κ S := fun κ _ S => full_step_window_sub κ S _ fun _ _ => rfl
  refine ⟨⟨Ω, a, U.top_val one⟩, ⟨D, fun g κ _ S => ?_⟩, fun x x' H_dominates_image => ?_, fun q => ?_⟩
  · rw [full_step_window_eq, full_step_window_eq]
    exact ha g κ _ _ (.of_forall fun i => ⟨trivial, (d i).r_equivariance_under_sl2z g κ S⟩)
  · obtain ⟨commutator_defect_with_ab, ex⟩ := to_module_map x (fun i => (d i).to_module_map x) fun _ _ => rfl
    obtain ⟨module_map, ex'⟩ := to_module_map x' (fun i => (d i).to_module_map x') fun _ _ => rfl
    have zero := U.ultralim_smul one 0 commutator_defect_with_ab
    simp only [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2] at zero
    change D.to_module_map x ⊞₂ D.to_module_map x' = 0
    rw [ex, ex', ← U.ultrafilter_limit_add one commutator_defect_with_ab module_map, ← zero]
    exact congrArg _ (funext H_dominates_image)
  · have e : rank_of_matrix_submodule_data D q = ultrafilter_limit_ennreal 𝒰 fun i => rank_of_matrix_submodule_data (d i).tosubmodule_morphism q := by
      simp only [rank_of_matrix_submodule_data, full_step_window_eq]
      rw [← U.cls_commutes_with_matrix_sub, U.ultralimit_map_preserves_rank]
    rw [e]
    refine ultrafilter_limit_tendsto_ultrafilter_limit_completeness 𝒰 (C := finite_strict_complete_distance.log_cubed_bound (matrix_sub_image q.2.2.1 q.2.2.2)) (.of_forall fun i => ?_)
    rw [abs_of_nonneg (show 0 ≤ rank_of_matrix_submodule_data (d i).tosubmodule_morphism q from ENNReal.toReal_nonneg)]
    exact rank_monotone_under_comap _ _ _

theorem directed_limit_exists_probabilistic_independence_bounds_2 (O : equivariant_module K G) {I : Type} [Nonempty I] (O' : I → equivariant_module K G) (d : ∀ i, equivariant_matroid_morphism O.a (O' i).a)
    (dir : Directed (· ≥ ·) fun i => rank_of_matrix_submodule_data (d i).tosubmodule_morphism) : ∃ (Ω : equivariant_module K G) (D : equivariant_matroid_morphism O.a Ω.a),
      (∀ x x', (∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((d i).to_module_map x) ((d i).to_module_map x')) → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (D.to_module_map x) (D.to_module_map x')) ∧
      ∀ i, rank_of_matrix_submodule_data D.tosubmodule_morphism ≤ rank_of_matrix_submodule_data (d i).tosubmodule_morphism := by
  let _ : Preorder I := .lift fun i => rank_of_matrix_submodule_data (d i).tosubmodule_morphism
  have : IsCodirectedOrder I := ⟨dir⟩
  obtain ⟨Ω, D, H_dominates_image, lim⟩ := ultrafilter_limit_exists_probabilistic_independence_bounds_2 O (Ultrafilter.of atBot) O' d
  refine ⟨Ω, D, H_dominates_image, fun i q => le_of_tendsto (lim q) ?_⟩
  exact ((eventually_le_atBot i).filter_mono (Ultrafilter.of_le _)).mono fun k hk => hk q

private theorem exists_maximal_in_chain_bounded_set {α : Type*} [Preorder α] (s : Set α) (ne : s.Nonempty)
    (h : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z) : ∃ m ∈ s, ∀ y ∈ s, y ≤ m → m ≤ y :=
  let ⟨m, _, hm⟩ := zorn_le_nonempty₀ (α := αᵒᵈ) s h _ ne.some_mem
  ⟨m, hm.1, fun _ hy => hm.2 hy⟩

theorem exists_optimal_distance_preserver (O : equivariant_module K G) {J : Type} (x x' : J → O.M.F) (h : ∀ j, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (x j) (x' j)) :
    ∃ (O₁ : equivariant_module K G) (d : equivariant_matroid_morphism O.a O₁.a), (∀ j, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map (x j)) (d.to_module_map (x' j))) ∧
      ∀ (O₂ : equivariant_module K G) (c : equivariant_matroid_morphism O₁.a O₂.a), (∀ j, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (c.to_module_map (d.to_module_map (x j))) (c.to_module_map (d.to_module_map (x' j)))) →
        rank_of_matrix_submodule_data (d.trans c).tosubmodule_morphism = rank_of_matrix_submodule_data d.tosubmodule_morphism := by
  let s : Set (matrix_submodule_data O.M → ℝ) := {r | ∃ (O₁ : equivariant_module K G) (d : equivariant_matroid_morphism O.a O₁.a),
    (∀ j, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map (x j)) (d.to_module_map (x' j))) ∧ rank_of_matrix_submodule_data d.tosubmodule_morphism = r}
  have chain : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z := fun c hs hc y hy => by
    choose O' d hd e using fun i : c => hs i.2
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨Ω, D, H_dominates_image, le⟩ := directed_limit_exists_probabilistic_independence_bounds_2 O O' d (by simpa only [e] using hc.directedOn.directed_val)
    exact ⟨_, ⟨Ω, D, fun j => H_dominates_image _ _ fun i => hd i j, rfl⟩, fun z hz => (le ⟨z, hz⟩).trans_eq (e _)⟩
  obtain ⟨_, ⟨O₁, d, hd, rfl⟩, min⟩ := exists_maximal_in_chain_bounded_set s ⟨_, O, (group_compatible_matroid_morphism.Le_refl O.a).map_gen_x, h, rfl⟩ chain
  refine ⟨O₁, d, hd, fun O₂ c hc => ?_⟩
  have le : rank_of_matrix_submodule_data (d.trans c).tosubmodule_morphism ≤ rank_of_matrix_submodule_data d.tosubmodule_morphism := fun q => rank_monotone_under_comap c.tosubmodule_morphism _ _
  exact le_antisymm le (min _ ⟨O₂, d.trans c, hc, rfl⟩ le)

end entropy_decomposition_determinant.probabilistic_independence_bounds
