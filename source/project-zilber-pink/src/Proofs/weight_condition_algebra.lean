module
public import Proofs.sieve_truncated_sequence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
namespace weight_condition_algebra
variable (ω : prime_weight_structure)

theorem weight_sum_equals_one {T : Finset Nat.Primes} (h : ω.S ⊆ T) : ∑ P ∈ T, ω.w P = 1 := by
  rw [← Finset.sum_subset h (fun P _ hP => ω.supp P hP)]
  exact ω.gaussian_sum_one_dim_bound

theorem weight_exception_sum_bound.mono {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.weight_exception_sum_bound ε Q) (hε : ε ≤ ε')
    (hQ : ∀ P ∈ ω.S, Q P → Q' P) : ω.weight_exception_sum_bound ε' Q' := by
  unfold prime_weight_structure.weight_exception_sum_bound at h ⊢
  rw [Finset.sum_filter] at h ⊢
  refine le_trans (Finset.sum_le_sum fun P hP => ?_) (h.trans hε)
  have h0 := ω.nonneg P
  have h1 := hQ P hP
  split_ifs <;> first | linarith | (exfalso; tauto)

theorem zero_of_all {Q : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, Q P) : ω.weight_exception_sum_bound 0 Q := by
  unfold prime_weight_structure.weight_exception_sum_bound
  rw [Finset.sum_filter]
  refine (Finset.sum_eq_zero fun P hP => ?_).le
  simp [h P hP]

theorem weight_exception_sum_bound.tower_le_prod {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.weight_exception_sum_bound ε Q) (h' : ω.weight_exception_sum_bound ε' Q') :
    ω.weight_exception_sum_bound (ε + ε') fun P => Q P ∧ Q' P := by
  unfold prime_weight_structure.weight_exception_sum_bound at h h' ⊢
  rw [Finset.sum_filter] at h h' ⊢
  have hs := add_le_add h h'
  rw [← Finset.sum_add_distrib] at hs
  refine le_trans (Finset.sum_le_sum fun P _ => ?_) hs
  have h0 := ω.nonneg P
  split_ifs <;> first | linarith | (exfalso; tauto)

theorem weight_condition_finset_sum {ι : Type} (s : Finset ι) (ε : ι → ℝ) (Q : ι → Nat.Primes → Prop)
    (h : ∀ i ∈ s, ω.weight_exception_sum_bound (ε i) (Q i)) : ω.weight_exception_sum_bound (∑ i ∈ s, ε i) fun P => ∀ i ∈ s, Q i P := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty]
    exact zero_of_all ω fun P _ i hi => by simp at hi
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    refine weight_exception_sum_bound.mono ω (weight_exception_sum_bound.tower_le_prod ω (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) le_rfl fun P _ hP i hi => ?_
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hP.1
    · exact hP.2 i hi'

theorem weighted_sum_bound_by_pointwise {g : Nat.Primes → ℝ} {B : ℝ} (h : ∀ P ∈ ω.S, g P ≤ B) : ∑ P ∈ ω.S, ω.w P * g P ≤ B := by
  calc ∑ P ∈ ω.S, ω.w P * g P ≤ ∑ P ∈ ω.S, ω.w P * B :=
        Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (h P hP) (ω.nonneg P)
    _ = B := by rw [← Finset.sum_mul, ω.gaussian_sum_one_dim_bound, one_mul]

end weight_condition_algebra
end additive_combinatorics_sieve
