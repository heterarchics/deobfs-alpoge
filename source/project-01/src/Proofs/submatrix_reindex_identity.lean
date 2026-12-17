import Proofs.lattice_basis_filtration

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Module Matrix
open bounded_height_framework_2.One (lead)

namespace matrix_submatrix_reindex
variable {F ι : Type} [Field F] {s : ℕ}

theorem matrix_submatrix_product_identity [Fintype ι] (A : Matrix ι ι F) (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    A * matrix_submatrix_truncation V C j = (A * (V * C)).submatrix id (Fin.castLE j.is_le) := by
  ext i k
  simp [matrix_submatrix_truncation, Matrix.mul_apply]

theorem extend_algebra_map (τ₀ : Fin s → ι) (j : Fin (s + 1)) (τ : Fin j → ι) :
    ∃ τ' : Fin s → ι, τ' ∘ Fin.castLE j.is_le = τ := by
  refine ⟨fun k => if h : k.val < j.val then τ ⟨k.val, h⟩ else τ₀ k, ?_⟩
  funext k
  simp [Fin.castLE, k.isLt]

theorem injective_mulvec_nonempty_index [Fintype ι] (V : Matrix ι (Fin s) F) (hV : Function.Injective V.mulVec) :
    Nonempty (Fin s → ι) := by
  by_cases hι : Nonempty ι
  · exact ⟨fun _ => hι.some⟩
  · rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      exact ⟨Fin.elim0⟩
    · exfalso
      have kernel_nonzero : (Pi.single (⟨0, hs⟩ : Fin s) (1 : F) : Fin s → F) ≠ 0 := by
        intro h
        have := congrFun h ⟨0, hs⟩
        simp at this
      exact kernel_nonzero (hV (funext fun i => (hι ⟨i⟩).elim))

theorem sum_truncation_equality (j : Fin (s + 1)) (f : Fin s → ℝ) :
    ∑ k : Fin j, f (Fin.castLE j.is_le k) = ∑ k : Fin s with k.val < j.val, f k := by
  refine Finset.sum_nbij (fun k => Fin.castLE j.is_le k) ?_ ?_ ?_ ?_
  · intro k _
    simp [Fin.castLE, k.isLt]
  · intro a _ b _ h
    exact Fin.castLE_injective _ h
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
    exact ⟨⟨k.val, hk⟩, by simp, rfl⟩
  · intro k _
    rfl

end matrix_submatrix_reindex

open matrix_submatrix_reindex in
theorem main_result_37 : matrix_submatrix_reindex := by
  intro h_total_deg_zero bounded_lie_approx F ι _ _ _ _ s V Φ S hSt C hC j T o o' ho ho'
  obtain ⟨h_result_34, conjunction_of_hyp, log_height_upper_bound_height_bounds_and_monotonicity⟩ := h_total_deg_zero F ι s V Φ S hSt C hC j
  obtain ⟨τ₀⟩ := injective_mulvec_nonempty_index V hSt.1
  have key := bounded_lie_approx F ι j (matrix_submatrix_truncation V C j) Φ S h_result_34 conjunction_of_hyp T o o' ?_ ?_
  · rw [← sum_truncation_equality j (fun k => Real.log (infinite_place_sup_norm_witt_vector_valuation_filtration_3 V (fun i => C i k)))]
    simpa only [log_height_upper_bound_height_bounds_and_monotonicity] using key
  · intro w hw τ
    obtain ⟨τ', hτ'⟩ := extend_algebra_map τ₀ j τ
    have h := ho w hw τ'
    rw [matrix_submatrix_product_identity, Matrix.submatrix_submatrix, ← hτ']
    simpa [lead] using h
  · intro w τ
    obtain ⟨τ', hτ'⟩ := extend_algebra_map τ₀ j τ
    have h := ho' w τ'
    rw [← hτ']
    simpa [lead, matrix_submatrix_truncation, Matrix.submatrix_submatrix] using h

end bounded_height_framework_2.witt_vector_valuation_filtration
