module

public import Proofs.pi_map_submodule_rank

@[expose] public section

namespace entropy_decomposition_determinant.matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {n : ℕ} {U : Fin n → M.Sub Unit}
  {T : Matrix (Fin n) (Fin n) K}

private theorem basis_vector_as_linear_combination (x : Fin n → M.W) (i : Fin n) :
    (fun _ : Unit => multiplicative_action_instance M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
  ext; simp [mulVec_apply_x, Finset.sum_apply]

theorem lower_triangular_map_le_identity_matrix_step_filtration_foundations_3 (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) :
    (singletons_iInf U).map T ≤ singletons_iInf U := by
  rintro _ ⟨x, hx, rfl⟩
  refine (pi_mem_iff_forall U _).2 fun i => ?_
  rw [basis_vector_as_linear_combination]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases le_or_gt j i with hj | hj
  · exact Submodule.smul_mem _ _ (hU hj ((pi_mem_iff_forall U x).1 hx j))
  · rw [hT i j hj, zero_smul]; exact Submodule.zero_mem _

theorem lower_triangular_invertible_map_is_identity (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) (hd : ∀ i, T i i ≠ 0) :
    (singletons_iInf U).preimage_2 T = singletons_iInf U := by
  refine le_antisymm (fun x hx => (pi_mem_iff_forall U x).2 fun i => ?_)
    fun x hx => lower_triangular_map_le_identity_matrix_step_filtration_foundations_3 hU hT ⟨x, hx, rfl⟩
  have hy := (pi_mem_iff_forall U _).1 hx
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have hi := hy i
    rw [basis_vector_as_linear_combination, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hi
    have hr : ∑ j ∈ Finset.univ.erase i, T i j • (fun _ : Unit => x j) ∈ (U i).1 := by
      refine Submodule.sum_mem _ fun j hj => ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
      · exact Submodule.smul_mem _ _ (hU h.le (ih j h))
      · rw [hT i j h, zero_smul]; exact Submodule.zero_mem _
    have hs := (Submodule.add_mem_iff_left _ hr).1 hi
    simpa [smul_smul, hd i] using Submodule.smul_mem _ (T i i)⁻¹ hs

end entropy_decomposition_determinant.matrix_step_filtration_foundations
