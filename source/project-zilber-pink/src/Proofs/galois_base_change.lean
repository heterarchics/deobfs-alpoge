module

public import Proofs.tensor_basis_extraction

@[expose] public section

open scoped BigOperators TensorProduct
noncomputable section
namespace entropy_decomposition_determinant.galois_correspondence_rank
open matroid_structure_entropy_decomposition_determinant_4
universe u

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F]
  [Algebra F K'] [IsScalarTower K F K'] {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι]
  [Fintype κ]

def quarter_min (K' : Type) [Field K'] [Algebra K K'] {W : Type u} [AddCommGroup W] [Module K W]
    (A : Submodule K (ι → W)) : Submodule K' (ι → K' ⊗[K] W) where
  carrier := {y | ∀ l : K' →ₗ[K] K, (fun i => submodule_finite_support_basis l (y i)) ∈ A}
  add_mem' ha hb l := by simpa only [Pi.add_def, map_add] using A.add_mem (ha l) (hb l)
  zero_mem' l := by simpa only [Pi.zero_def, map_zero] using A.zero_mem
  smul_mem' c y hy l := by
    simpa only [Pi.smul_apply, smul_coord] using hy (l ∘ₗ LinearMap.mulLeft K c)

omit [Fintype ι] in
theorem base_change_contains_image {W : Type u} [AddCommGroup W] [Module K W] {A : Submodule K (ι → W)}
    {x : ι → W} (hx : x ∈ A) :
    one_2 K' x ∈ quarter_min K' A := fun l => by simpa [one_2, Pi.smul_def] using A.smul_mem (l 1) hx

section Helpers
variable {W : Type u} [AddCommGroup W] [Module K W]

private theorem base_change_commutes_with_matrix_action (t : Matrix κ ι K) (x : ι → W) :
    one_2 K' (multiplicative_action_instance W t x) = multiplicative_action_instance (K' ⊗[K] W) (t.map (algebraMap K K')) (one_2 K' x) := by
  funext k
  simp [one_2, mulVec_apply_x, TensorProduct.tmul_sum, TensorProduct.tmul_smul, algebraMap_smul]

private theorem functional_composition_identity (l : K' →ₗ[K] K) (t : Matrix κ ι K) (z : ι → K' ⊗[K] W) :
    (fun k => submodule_finite_support_basis l (multiplicative_action_instance _ (t.map (algebraMap K K')) z k)) = multiplicative_action_instance W t fun i => submodule_finite_support_basis l (z i) := by
  funext k
  simp [mulVec_apply_x, map_sum, algebraMap_smul]

private theorem membership_via_functionals {S : Submodule K' (ι → K' ⊗[K] W)} {y : ι → K' ⊗[K] W}
    (h : ∀ l : K' →ₗ[K] K, one_2 K' (fun i => submodule_finite_support_basis l (y i)) ∈ S) : y ∈ S := by
  refine submodule_membership_via_injectivity (Module.Basis.singleton Unit K) fun π => ?_
  convert h (four_point_cayley_matrix (Module.Basis.singleton Unit K) π ()) using 1
  funext i
  simp [inj, one_2, tensor_extraction]

private theorem pi_mem_iff_forall_slice_mem {M : matroid_structure_entropy_decomposition_determinant_4.{u} K} {J ι₀ : Type} [Fintype J] [Fintype ι₀] {A : J → M.Sub ι₀}
    {x : ι₀ × J → M.W} : x ∈ (Sub.iInf_mem_x A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 := by
  simp only [Sub.iInf_mem_x, Submodule.mem_iInf, Submodule.mem_comap]
  rfl
end Helpers

structure galois_correspondence_structure {M : matroid_structure_entropy_decomposition_determinant_4.{u} K} (b : Module.Basis n K F) (S : Submodule K' (ι → K' ⊗[K] M.W))
    (X : M.Sub (ι × n)) : Prop where
  injective_linear_map_preserves_set_membership : ∀ x ∈ X.1, inj K' b x ∈ S
  ret_mem : ∀ y ∈ S, ∀ π : K' →ₗ[F] F, tensor_extraction b π y ∈ X.1

namespace galois_correspondence_structure
section PP
variable {M : matroid_structure_entropy_decomposition_determinant_4.{u} K} {b : Module.Basis n K F} {S S' : Submodule K' (ι → K' ⊗[K] M.W)}
  {X X' : M.Sub (ι × n)} {T : Submodule K' (κ → K' ⊗[K] M.W)} {Y : M.Sub (κ × n)}

theorem iff_not_succ (h : galois_correspondence_structure b S X) (h' : galois_correspondence_structure b S' X') : S ≤ S' ↔ X ≤ X' := by
  obtain ⟨π, hπ⟩ := exists_unital_linear_map_to_base_galois_correspondence_rank_3 F K'
  exact ⟨fun hS x hx => inverse_map_left_inverse_galois_correspondence_rank b π hπ x ▸ h'.ret_mem _ (hS (h.injective_linear_map_preserves_set_membership x hx)) π,
    fun hX y hy => submodule_membership_via_injectivity b fun π => h'.injective_linear_map_preserves_set_membership _ (hX (h.ret_mem y hy π))⟩

theorem supported_on_finset_eta_unique (h : galois_correspondence_structure b S X) (h' : galois_correspondence_structure b S' X) : S = S' :=
  le_antisymm ((h.iff_not_succ h').2 le_rfl) ((h'.iff_not_succ h).2 le_rfl)

theorem supported_on_finset_xi_unique (h : galois_correspondence_structure b S X) (h' : galois_correspondence_structure b S X') : X = X' :=
  le_antisymm ((h.iff_not_succ h').1 le_rfl) ((h'.iff_not_succ h).1 le_rfl)

theorem bot_2 (b : Module.Basis n K F) : galois_correspondence_structure b (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) ⊥ :=
  ⟨fun x hx => by simp [(Submodule.mem_bot K).1 hx, basis_injection_zero_galois_correspondence_rank_3],
   fun y hy π => by simp [(Submodule.mem_bot K').1 hy, inverse_map_zero]⟩

theorem good_map_inter (h : galois_correspondence_structure b S X) (h' : galois_correspondence_structure b S' X') : galois_correspondence_structure b (S ⊓ S') (X ⊓ X') :=
  ⟨fun x hx => ⟨h.injective_linear_map_preserves_set_membership x hx.1, h'.injective_linear_map_preserves_set_membership x hx.2⟩,
   fun y hy π => ⟨h.ret_mem y hy.1 π, h'.ret_mem y hy.2 π⟩⟩

theorem height_sup_le_bounded_arithmetic_instances_3 (h : galois_correspondence_structure b S X) (h' : galois_correspondence_structure b S' X') : galois_correspondence_structure b (S ⊔ S') (X ⊔ X') :=
  ⟨fun x hx => by
    obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hx
    exact block_diagonal_submatrix_mulVec_injective (K' := K') b a a' ▸ Submodule.add_mem_sup (h.injective_linear_map_preserves_set_membership a ha) (h'.injective_linear_map_preserves_set_membership a' ha'),
   fun y hy π => by
    obtain ⟨s, hs, s', hs', rfl⟩ := Submodule.mem_sup.1 hy
    exact inverse_map_additive b π s s' ▸ Submodule.add_mem_sup (h.ret_mem s hs π) (h'.ret_mem s' hs' π)⟩

theorem map (h : galois_correspondence_structure b S X) (t : Matrix κ ι F) :
    galois_correspondence_structure b (S.map (multiplicative_action_instance _ (t.map (algebraMap F K')))) (X.map (blockExpand b t)) :=
  ⟨fun x hx => by
    obtain ⟨x₀, hx₀, rfl⟩ := Submodule.mem_map.1 hx
    exact basis_injection_matrix_commute (K' := K') b t x₀ ▸ Submodule.mem_map_of_mem (h.injective_linear_map_preserves_set_membership x₀ hx₀),
   fun y hy π => by
    obtain ⟨y₀, hy₀, rfl⟩ := Submodule.mem_map.1 hy
    exact inverse_map_matrix_commute b π t y₀ ▸ Submodule.mem_map_of_mem (h.ret_mem y₀ hy₀ π)⟩

theorem preimage_2 (h : galois_correspondence_structure b T Y) (t : Matrix κ ι F) :
    galois_correspondence_structure b (T.comap (multiplicative_action_instance _ (t.map (algebraMap F K')))) (Y.preimage_2 (blockExpand b t)) :=
  ⟨fun x hx => (basis_injection_matrix_commute (K' := K') b t x ▸ h.injective_linear_map_preserves_set_membership _ (Submodule.mem_comap.1 hx) :),
   fun y hy π => (inverse_map_matrix_commute b π t y ▸ h.ret_mem _ (Submodule.mem_comap.1 hy) π :)⟩

theorem quarter_min (b : Module.Basis n K F) (A : M.Sub ι) :
    galois_correspondence_structure b (quarter_min K' A.1) (Sub.iInf_mem_x fun _ : n => A) :=
  ⟨fun x hx l => by
    simpa [inj, map_sum, Finset.sum_fn] using
      A.1.sum_mem (t := Finset.univ) fun m _ => A.1.smul_mem (l (algebraMap F K' (b m)))
        (pi_mem_iff_forall_slice_mem.1 hx m),
   fun y hy π => pi_mem_iff_forall_slice_mem.2 fun j => hy (four_point_cayley_matrix b π j)⟩

theorem submodule_eq_image_of_mul_vec [DecidableEq ι] (h : galois_correspondence_structure b S X) :
    S = (galois_correspondence_rank.quarter_min K' X.1).map (multiplicative_action_instance _ ((block_diagonal_basis_matrix b ι).map (algebraMap F K'))) := by
  refine le_antisymm (fun y hy => submodule_membership_via_injectivity b fun π => basis_injection_via_matrix (K' := K') b
    (tensor_extraction b π y) ▸ Submodule.mem_map_of_mem (base_change_contains_image (h.ret_mem y hy π))) ?_
  rintro _ ⟨z, hz, rfl⟩
  refine submodule_membership_via_injectivity b fun π => ?_
  rw [inverse_map_matrix_commute, basis_injection_matrix_commute, basis_injection_expand_galois_correspondence_rank_3, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul, basis_injection_via_matrix]
  exact S.smul_mem _ (h.injective_linear_map_preserves_set_membership _ (pi_mem_iff_forall_slice_mem.1 ((galois_correspondence_structure.quarter_min b X).ret_mem z hz π) l))
end PP

theorem up {M : finite_strict_complete_distance.{u} K} {E m : Type} [Field E] [Algebra K E] [Algebra E K']
    [IsScalarTower K E K'] [Fintype m] [DecidableEq m] {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)}
    (h : galois_correspondence_structure b S X) (φ : F →ₐ[K] E) (hφ : ∀ s, algebraMap E K' (φ s) = algebraMap F K' s)
    (c : Module.Basis m K E) :
    ∃ Y : M.Sub (ι × m), galois_correspondence_structure c S Y ∧
      Fintype.card n * finite_strict_complete_distance.theta_log_map Y = Fintype.card m * finite_strict_complete_distance.theta_log_map X := by
  classical
  have hX := h.supported_on_finset_xi_unique (h.submodule_eq_image_of_mul_vec ▸ (galois_correspondence_structure.quarter_min (K' := K') b X).map (block_diagonal_basis_matrix b ι))
  refine ⟨(Sub.iInf_mem_x fun _ : m => X).map (blockExpand c ((block_diagonal_basis_matrix b ι).map φ)), ?_, ?_⟩
  · simpa [Matrix.map_map, Function.comp_def, hφ, ← h.submodule_eq_image_of_mul_vec] using
      (galois_correspondence_structure.quarter_min (K' := K') c X).map ((block_diagonal_basis_matrix b ι).map φ)
  · rw [rank_algebraMap_swap_galois_correspondence_rank_3 φ b c (block_diagonal_basis_matrix b ι) X, ← hX]
end galois_correspondence_structure

section transfer_data_structure_weight_decomposition_proximity
variable {M : matroid_structure_entropy_decomposition_determinant_4.{u} K}

theorem span_inf_comm (A B : M.Sub ι) : quarter_min K' (A ⊓ B).1 = quarter_min K' A.1 ⊓ quarter_min K' B.1 :=
  SetLike.ext fun _ => forall_and

theorem span_top_eq_top : quarter_min K' (⊤ : M.Sub ι).1 = ⊤ :=
  eq_top_iff.2 fun _ _ _ => Submodule.mem_top

theorem span_bot_eq_bot : quarter_min K' (⊥ : M.Sub ι).1 = ⊥ :=
  eq_bot_iff.2 fun y hy => membership_via_functionals fun l => by
    rw [(Submodule.mem_bot K).1 (hy l)]; simp [funext_iff, one_2]

theorem span_sup_comm (A B : M.Sub ι) : quarter_min K' (A ⊔ B).1 = quarter_min K' A.1 ⊔ quarter_min K' B.1 := by
  refine le_antisymm (fun y hy => membership_via_functionals fun l => ?_)
    (sup_le (fun _ hy l => Submodule.mem_sup_left (hy l))
      fun _ hy l => Submodule.mem_sup_right (hy l))
  obtain ⟨a, ha, a', ha', he⟩ := Submodule.mem_sup.1 (hy l)
  rw [← he, show one_2 K' (a + a') = _ from funext fun _ => TensorProduct.tmul_add _ _ _]
  exact Submodule.add_mem_sup (base_change_contains_image ha) (base_change_contains_image ha')

theorem span_map_comm (t : Matrix κ ι K) (A : M.Sub ι) :
    quarter_min K' (A.map t).1 = (quarter_min K' A.1).map (multiplicative_action_instance _ (t.map (algebraMap K K'))) := by
  refine le_antisymm (fun y hy => membership_via_functionals fun l => ?_) ?_
  · obtain ⟨a, ha, he⟩ := Submodule.mem_map.1 (hy l)
    exact he ▸ base_change_commutes_with_matrix_action (K' := K') t a ▸ Submodule.mem_map_of_mem (base_change_contains_image ha)
  · rintro _ ⟨z, hz, rfl⟩ l
    exact functional_composition_identity l t z ▸ Submodule.mem_map_of_mem (hz l)

theorem span_comap_comm (t : Matrix κ ι K) (B : M.Sub κ) :
    quarter_min K' (B.preimage_2 t).1 = (quarter_min K' B.1).comap (multiplicative_action_instance _ (t.map (algebraMap K K'))) :=
  SetLike.ext fun _ => forall_congr' fun l => by rw [functional_composition_identity]; rfl
end transfer_data_structure_weight_decomposition_proximity

end entropy_decomposition_determinant.galois_correspondence_rank
