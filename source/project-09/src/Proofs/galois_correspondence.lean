module

public import Proofs.tensor_extraction_maps

@[expose] public section

open scoped BigOperators TensorProduct
noncomputable section
namespace entropy_decomposition_determinant.galois_correspondence_rank
open matroid_structure_entropy_decomposition_determinant_2
universe u
set_option linter.unusedSectionVars false

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype κ]

def span_2 (K' : Type) [Field K'] [Algebra K K'] {W : Type u} [AddCommGroup W] [Module K W]
    (A : Submodule K (ι → W)) : Submodule K' (ι → K' ⊗[K] W) where
  carrier := {y | ∀ l : K' →ₗ[K] K, (fun i => mv_polynomial_var_image l (y i)) ∈ A}
  add_mem' ha hb l := by simp only [Pi.add_apply, map_add]; exact A.add_mem (ha l) (hb l)
  zero_mem' l := by simp only [Pi.zero_apply, map_zero]; exact A.zero_mem
  smul_mem' c y hy l := by simpa only [Pi.smul_apply, smul_component] using hy _

omit [Fintype ι] in
theorem scalar_extension_contains_image {W : Type u} [AddCommGroup W] [Module K W] {A : Submodule K (ι → W)} {x : ι → W} (hx : x ∈ A) :
    multiset_nil K' x ∈ span_2 K' A := fun l => by simp only [multiset_nil, tensor_lsmul_equiv_apply]; exact A.smul_mem (l 1) hx

structure galois_correspondence_structure {M : matroid_structure_entropy_decomposition_determinant_2.{u} K} (b : Module.Basis n K F) (S : Submodule K' (ι → K' ⊗[K] M.W))
    (X : M.Sub (ι × n)) : Prop where
  injective_linear_map_preserves_set_membership : ∀ x ∈ X.1, inj K' b x ∈ S
  ret_mem : ∀ y ∈ S, ∀ π : K' →ₗ[F] F, tensor_extraction b π y ∈ X.1

namespace galois_correspondence_structure
section PP
variable {M : matroid_structure_entropy_decomposition_determinant_2.{u} K} {b : Module.Basis n K F} {S S' : Submodule K' (ι → K' ⊗[K] M.W)} {X X' : M.Sub (ι × n)}
  {T : Submodule K' (κ → K' ⊗[K] M.W)} {Y : M.Sub (κ × n)}

theorem correlated_preserves_order (h : galois_correspondence_structure b S X) (h' : galois_correspondence_structure b S' X') : S ≤ S' ↔ X ≤ X' := by
  refine ⟨fun l x hx => ?_, fun l y hy => submodule_membership_via_projections_galois_correspondence_rank b fun π => h'.injective_linear_map_preserves_set_membership _ (l (h.ret_mem y hy π))⟩
  obtain ⟨π, hπ⟩ := exists_unital_linear_map_to_base_galois_correspondence_rank_2 F K'
  rw [← inj_left_inverse_of_pi_one b π hπ x]
  exact h'.ret_mem _ (l (h.injective_linear_map_preserves_set_membership x hx)) π

theorem supported_on_finset_eta_unique (h : galois_correspondence_structure b S X) (h' : galois_correspondence_structure b S' X) : S = S' :=
  le_antisymm ((h.correlated_preserves_order h').2 le_rfl) ((h'.correlated_preserves_order h).2 le_rfl)

theorem supported_on_finset_xi_unique (h : galois_correspondence_structure b S X) (h' : galois_correspondence_structure b S X') : X = X' :=
  le_antisymm ((h.correlated_preserves_order h').1 le_rfl) ((h'.correlated_preserves_order h).1 le_rfl)

theorem app_bot (b : Module.Basis n K F) : galois_correspondence_structure b (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) ⊥ :=
  ⟨fun x hx => by rw [Sub.mem_submodule_bot_iff.1 hx, basis_injection_zero_galois_correspondence_rank_2]; exact zero_mem _,
    fun y hy π => by rw [(Submodule.mem_bot _).1 hy, tensor_extraction_zero]; exact zero_mem _⟩

theorem combine_x (h : galois_correspondence_structure b S X) (h' : galois_correspondence_structure b S' X') : galois_correspondence_structure b (S ⊓ S') (X ⊓ X') :=
  ⟨fun x hx => ⟨h.injective_linear_map_preserves_set_membership x hx.1, h'.injective_linear_map_preserves_set_membership x hx.2⟩, fun y hy π => ⟨h.ret_mem y hy.1 π, h'.ret_mem y hy.2 π⟩⟩

theorem sup_2 (h : galois_correspondence_structure b S X) (h' : galois_correspondence_structure b S' X') : galois_correspondence_structure b (S ⊔ S') (X ⊔ X') := by
  refine ⟨fun x hx => ?_, fun y hy π => ?_⟩
  · obtain ⟨a, ha, a', ha', rfl⟩ := Sub.submodule_sup_mem_iff.1 hx
    rw [basis_injection_additive_galois_correspondence_rank_2]
    exact Submodule.add_mem_sup (h.injective_linear_map_preserves_set_membership a ha) (h'.injective_linear_map_preserves_set_membership a' ha')
  · obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hy
    rw [tensor_extraction_additive]
    exact Submodule.add_mem_sup (h.ret_mem a ha π) (h'.ret_mem a' ha' π)

theorem map (h : galois_correspondence_structure b S X) (t : Matrix κ ι F) :
    galois_correspondence_structure b (S.map (base_tag_true _ (t.map (algebraMap F K')))) (X.map (blockExpand b t)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, h.injective_linear_map_preserves_set_membership x hx, (matrix_inj_commute b t x).symm⟩
  · rintro _ ⟨y, hy, rfl⟩ π
    exact ⟨_, h.ret_mem y hy π, (tensor_matrix_map_commute b π t y).symm⟩

theorem reindex_T (h : galois_correspondence_structure b T Y) (t : Matrix κ ι F) :
    galois_correspondence_structure b (T.comap (base_tag_true _ (t.map (algebraMap F K')))) (Y.reindex_T (blockExpand b t)) :=
  ⟨fun x hx => by rw [Submodule.mem_comap, ← matrix_inj_commute]; exact h.injective_linear_map_preserves_set_membership _ hx,
    fun y hy π => by rw [Sub.mem_sub_comap, ← tensor_matrix_map_commute]; exact h.ret_mem _ hy π⟩

theorem span_2 (b : Module.Basis n K F) (A : M.Sub ι) : galois_correspondence_structure b (span_2 K' A.1) (Sub.Sub_prod fun _ : n => A) := by
  refine ⟨fun x hx => ?_, fun y hy π => Sub.mem_sub_iSup.2 fun l => hy (submodule_x b π l)⟩
  rw [basis_injection_expand_galois_correspondence_rank_2]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (scalar_extension_contains_image (Sub.mem_sub_iSup.1 hx l))

theorem eq_map_of_span [DecidableEq ι] (h : galois_correspondence_structure b S X) :
    S = (galois_correspondence_rank.span_2 K' X.1).map (base_tag_true _ ((block_diagonal_basis_matrix b ι).map (algebraMap F K'))) := by
  refine le_antisymm (fun y hy => submodule_membership_via_projections_galois_correspondence_rank b fun π => ?_) ?_
  · exact Submodule.mem_map.2 ⟨_, scalar_extension_contains_image (h.ret_mem y hy π), matrix_mul_inj_equals_inj b _⟩
  · rw [Submodule.map_le_iff_le_comap]
    refine fun y hy => submodule_membership_via_projections_galois_correspondence_rank b fun π => ?_
    rw [basis_injection_expand_galois_correspondence_rank_2]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [Submodule.mem_comap, matrix_mul_inj_equals_inj]
    exact h.injective_linear_map_preserves_set_membership _ (hy (submodule_x b π l))
end PP

theorem up {M : finite_strict_complete_distance.{u} K} {E m : Type} [Field E] [Algebra K E] [Algebra E K'] [IsScalarTower K E K'] [Fintype m]
    [DecidableEq m] {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)}
    (h : galois_correspondence_structure b S X) (φ : F →ₐ[K] E) (hφ : ∀ s, algebraMap E K' (φ s) = algebraMap F K' s)
    (c : Module.Basis m K E) :
    ∃ Y : M.Sub (ι × m), galois_correspondence_structure c S Y ∧ Fintype.card n * finite_strict_complete_distance.log_cubed_bound Y = Fintype.card m * finite_strict_complete_distance.log_cubed_bound X := by
  classical
  have hX : (Sub.Sub_prod fun _ : n => X).map (blockExpand b (block_diagonal_basis_matrix b ι)) = X :=
    ((span_2 b X).map (block_diagonal_basis_matrix b ι)).supported_on_finset_xi_unique (by rwa [← h.eq_map_of_span])
  have e : ((block_diagonal_basis_matrix b ι).map φ).map (algebraMap E K') = (block_diagonal_basis_matrix b ι).map (algebraMap F K') :=
    Matrix.ext fun _ _ => hφ _
  have hY := (span_2 (K' := K') c X).map ((block_diagonal_basis_matrix b ι).map φ)
  rw [e, ← h.eq_map_of_span] at hY
  exact ⟨_, hY, by rw [rank_algebraMap_swap_galois_correspondence_rank_2 φ b c, hX]⟩
end galois_correspondence_structure

section centralizer_extension
variable {M : matroid_structure_entropy_decomposition_determinant_2.{u} K}

theorem inf_galois_correspondence_rank (A B : M.Sub ι) : span_2 K' (A ⊓ B).1 = span_2 K' A.1 ⊓ span_2 K' B.1 :=
  Submodule.ext fun _ => forall_and

theorem top_galois_correspondence_rank : span_2 K' (⊤ : M.Sub ι).1 = ⊤ := top_unique fun _ _ _ => trivial

theorem bot_galois_correspondence_rank : span_2 K' (⊥ : M.Sub ι).1 = ⊥ := by
  have h := galois_correspondence_structure.span_2 (K' := K') (.singleton Unit K) (⊥ : M.Sub ι)
  rw [Sub.submodule_iinf_bot] at h
  exact h.supported_on_finset_eta_unique (.app_bot _)

theorem sup_galois_correspondence_rank (A B : M.Sub ι) : span_2 K' (A ⊔ B).1 = span_2 K' A.1 ⊔ span_2 K' B.1 := by
  have h := galois_correspondence_structure.span_2 (K' := K') (.singleton Unit K) (A ⊔ B)
  rw [Sub.sub_sup_sup_commute] at h
  exact h.supported_on_finset_eta_unique ((galois_correspondence_structure.span_2 _ A).sup_2 (.span_2 _ B))

theorem map_galois_correspondence_rank (t : Matrix κ ι K) (A : M.Sub ι) :
    span_2 K' (A.map t).1 = (span_2 K' A.1).map (base_tag_true _ (t.map (algebraMap K K'))) := by
  have h := (galois_correspondence_structure.span_2 (K' := K') (.singleton Unit K) A).map (t.map (algebraMap K K))
  rw [blockExpand_map_algebraMap_eq_blockDiagonal, blockDiag_map_submodule] at h
  exact (galois_correspondence_structure.span_2 _ _).supported_on_finset_eta_unique h

theorem comap_galois_correspondence_rank (t : Matrix κ ι K) (B : M.Sub κ) :
    span_2 K' (B.reindex_T t).1 = (span_2 K' B.1).comap (base_tag_true _ (t.map (algebraMap K K'))) := by
  refine Submodule.ext fun y => forall_congr' fun l => iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [mulVec_apply_x]
end centralizer_extension

end entropy_decomposition_determinant.galois_correspondence_rank
