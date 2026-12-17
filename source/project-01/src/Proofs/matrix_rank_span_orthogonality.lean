import Proofs.matrix_rank_span

namespace matrix_quadratic_forms_2.solution_search_encoding

open Submodule Module

variable {R F α α' β : Type} [CommRing R] [DecidableEq R] [Field F] [Fintype α] [Fintype α'] [Fintype β] {φ : R →+* F}
  (h : Function.Injective φ) {A : α → β → R} {A' : α' → β → R}
include h

private theorem matrix_rank_equals_span_finite_rank (A : α → β → R) :
    matrix_rank A = finrank F (span F (Set.range fun a => φ ∘ A a)) := by
  classical
  exact (rank_preserved_under_injective_ring_homomorphism h A).symm.trans (matrix_rank_equals_span_finrank_over_field _)

theorem rank_eq_iff_same_span : (matrix_rank (Sum.elim A A') = matrix_rank A ∧ matrix_rank A = matrix_rank A') ↔
    span F (Set.range fun a => φ ∘ A a) = span F (Set.range fun a => φ ∘ A' a) := by
  have e : (Set.range fun a => φ ∘ Sum.elim A A' a) =
      (Set.range fun a => φ ∘ A a) ∪ Set.range fun a => φ ∘ A' a := Sum.range_eq _
  simp only [matrix_rank_equals_span_finite_rank h]
  rw [e, span_union]
  refine ⟨fun ⟨h₁, h₂⟩ => ?_, fun k => by rw [k, sup_idem]; exact ⟨rfl, rfl⟩⟩
  exact (eq_of_le_of_finrank_eq le_sup_left h₁.symm).trans
    (eq_of_le_of_finrank_eq le_sup_right (h₁.trans h₂).symm).symm

theorem orthogonal_complement_rank_characterization : ((∀ a a', ∑ b, A a b * A' a' b = 0) ∧ matrix_rank A + matrix_rank A' = Fintype.card β) ↔
    ∀ v : β → F, (∀ a', ∑ b, v b * φ (A' a' b) = 0) ↔ v ∈ span F (Set.range fun a => φ ∘ A a) := by
  classical
  let N : Matrix α' β F := Matrix.of fun a' b => φ (A' a' b)
  have mem : ∀ v, v ∈ LinearMap.ker N.mulVecLin ↔ ∀ a', ∑ b, v b * φ (A' a' b) = 0 := fun v => by
    simp [N, funext_iff, Matrix.mulVec, dotProduct, mul_comm]
  have null : matrix_rank A' + finrank F (LinearMap.ker N.mulVecLin) = Fintype.card β := by
    rw [matrix_rank_equals_span_finite_rank h, ← Module.finrank_fintype_fun_eq_card F, ← N.mulVecLin.finrank_range_add_finrank_ker]
    exact congrArg (· + _) N.rank_eq_finrank_span_row.symm
  have le : (∀ a a', ∑ b, A a b * A' a' b = 0) ↔
      span F (Set.range fun a => φ ∘ A a) ≤ LinearMap.ker N.mulVecLin := by
    simp only [span_le, Set.range_subset_iff, SetLike.mem_coe, mem, Function.comp_apply, ← map_mul, ← map_sum,
      map_eq_zero_iff φ h]
  simp only [← mem]
  rw [le, matrix_rank_equals_span_finite_rank h A, ← SetLike.ext_iff]
  exact ⟨fun k => (eq_of_le_of_finrank_eq k.1 (by omega)).symm, fun k => ⟨k.ge, by rw [← k]; omega⟩⟩

end matrix_quadratic_forms_2.solution_search_encoding
