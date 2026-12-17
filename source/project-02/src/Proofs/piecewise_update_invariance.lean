import Proofs.valuation_size_bounds

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module Set
open scoped NNReal Classical

namespace matrix_update_cone_properties

variable {G : Type} [AddCommGroup G] {C valuation_subring_integrality_condition_def : Set G} {r : ℕ} {I : (Fin (r + 1) → G) → ℝ} (h : Inter C valuation_subring_integrality_condition_def I)
include h

theorem update_swap_invariance (A : Fin (r + 1) → G) (j : Fin (r + 1)) (B : G) :
    I (Function.update A j B) = I (Fin.cons B (Fin.tail (A ∘ Equiv.swap 0 j))) := by
  rw [← h.symm (Equiv.swap 0 j), Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_right,
    ← Fin.update_cons_zero ((A ∘ Equiv.swap 0 j) 0), Fin.cons_self_tail]

theorem hom (A : Fin (r + 1) → G) (hA : ∀ j, A j ∈ C) (j : Fin (r + 1)) {B : G} (hB : B ∈ C) {a : ℕ} (ha : 0 < a) :
    I (Function.update A j (a • B)) = a * I (Function.update A j B) := by
  simp only [update_swap_invariance h]
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    rw [succ_nsmul, h.add (Fin.tail (A ∘ Equiv.swap 0 j)) (fun _ => hA _) _ (h.toconvex_cone_data.convex_set_nat_smul_mem hB ha) _ hB, ih]
    push_cast
    ring

omit h [AddCommGroup G] in
theorem mem_3 {ι : Type} (s : Finset ι) {A A' : ι → G} (hA : ∀ j, A j ∈ C) (hA' : ∀ j, A' j ∈ C) (j : ι)
    [∀ j, Decidable (j ∈ s)] : s.piecewise A' A j ∈ C := s.piecewise_cases A' A (fun x : G => x ∈ C) (hA' j) (hA j)

omit h [AddCommGroup G] in
theorem finset_membership_weight {ι : Type} [DecidableEq ι] {s : Finset ι} (A A' : ι → G) {j : ι} (hj : j ∉ s) :
    Function.update (s.piecewise A' A) j (A j) = s.piecewise A' A :=
  Function.update_eq_self_iff.2 (s.piecewise_eq_of_notMem _ _ hj).symm

end matrix_update_cone_properties

open matrix_update_cone_properties in
theorem opaque_prop_n_theorem : inter_implies_pair_prop := by
  intro G _ C valuation_subring_integrality_condition_def r I h
  refine ⟨fun A hA j B hB B' hB' => ?_, fun A A' hA hA' he => ?_, fun A hA a ha => ?_⟩
  · simp only [update_swap_invariance h]
    exact h.add _ (fun _ => hA _) _ hB _ hB'
  · have : ∀ s : Finset (Fin (r + 1)), I A ≤ I (s.piecewise A' A) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.piecewise_insert, update_swap_invariance h]
        rw [← finset_membership_weight A A' hj, update_swap_invariance h] at ih
        exact ih.trans (h.mono _ (fun _ => mem_3 s hA hA' _) _ (hA j) _ (hA' j) (he j))
    simpa using this Finset.univ
  · have : ∀ s : Finset (Fin (r + 1)), I (s.piecewise (fun j => a j • A j) A) = (∏ j ∈ s, (a j : ℝ)) * I A := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.piecewise_insert, hom h _ (fun _ => mem_3 s hA (fun i => h.toconvex_cone_data.convex_set_nat_smul_mem (hA i) (ha i)) _) j (hA j)
          (ha j), finset_membership_weight A _ hj, ih, Finset.prod_insert hj, mul_assoc]
    simpa using this Finset.univ

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
