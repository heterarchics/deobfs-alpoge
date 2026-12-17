module

public import Proofs.pi_submodule_lattice

@[expose] public section

namespace entropy_decomposition_determinant.matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {n : ℕ} {U : Fin n → M.Sub Unit} {T : Matrix (Fin n) (Fin n) K}

theorem lower_triangular_map_le_identity_matrix_step_filtration_foundations_2 (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) : (singletons_iInf U).map T ≤ singletons_iInf U := by
  rintro _ ⟨x, hx, rfl⟩
  refine (pi_sub_mem_iff U _).2 fun i => ?_
  have e : (fun _ : Unit => base_tag_true M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [base_tag_true]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge i j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((pi_sub_mem_iff U x).1 hx j))

theorem unit_diagonal_triangular_map_eq_identity (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) (hd : ∀ i, T i i ≠ 0) :
    (singletons_iInf U).reindex_T T = singletons_iInf U := by
  refine le_antisymm (fun x hx => (pi_sub_mem_iff U x).2 fun i => ?_) fun x hx => lower_triangular_map_le_identity_matrix_step_filtration_foundations_2 hU hT ⟨x, hx, rfl⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have e : (fun _ : Unit => x i) = (T i i)⁻¹ • ((fun _ : Unit => base_tag_true M.W T x i) -
        ∑ j ∈ Finset.univ.erase i, T i j • fun _ : Unit => x j) := by
      funext u
      simp [base_tag_true, smul_smul, hd i]
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ((pi_sub_mem_iff U _).1 hx i) (Submodule.sum_mem _ fun j hj => ?_))
    rcases (Finset.ne_of_mem_erase hj).lt_or_gt with h | h
    · exact Submodule.smul_mem _ _ (hU h.le (ih j h))
    · rw [hT i j h, zero_smul]
      exact Submodule.zero_mem _

end entropy_decomposition_determinant.matrix_step_filtration_foundations
