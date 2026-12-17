module

public import Proofs.relation_measure_decomposition

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.iterative_intersection_lifted_coefficients

open entropy_decomposition_determinant

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def Z_F_property (T : ring_like_structure_on_relation) (S : T.Sub ι) (r : ℕ → Matrix κ ι ℤ) : ℕ → T.Sub ι
  | 0 => S
  | t + 1 => Z_F_property T S r t ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (r t) ⊥

theorem iterative_intersection_stays_in_class (T : ring_like_structure_on_relation) {S : T.Sub ι} (hS : S ∈ T.C ι) (r : ℕ → Matrix κ ι ℤ) (t : ℕ) :
    Z_F_property T S r t ∈ T.C ι := by
  induction t with
  | zero => exact hS
  | succ t ih => exact T.inf_map_2 (r t) (Z_F_property T S r t) ih ⊥ (T.bot_mem' κ)

theorem step_monotone_in_j (T : ring_like_structure_on_relation) {S S' : T.Sub ι} (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (t : ℕ) :
    Z_F_property T S' r t ≤ Z_F_property T S r t := by
  induction t with
  | zero => exact h
  | succ t ih => exact inf_le_inf_right _ ih

theorem telescoping_sum_equals_relation (T : ring_like_structure_on_relation) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (n : ℕ) :
    ∑ t ∈ Finset.range n, T.rel ((Z_F_property T S r t).map (r t)) ((Z_F_property T S' r t).map (r t)) +
      T.rel (Z_F_property T S r n) (Z_F_property T S' r n) = T.rel S S' := by
  induction n with
  | zero => simp [Z_F_property]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, ← ih]
    congr 1
    exact (rel_decomposition_map T (iterative_intersection_stays_in_class T hS r n) (iterative_intersection_stays_in_class T hS' r n) (step_monotone_in_j T h r n) (r n)).symm

theorem partial_telescoping_sum_le_relation (T : ring_like_structure_on_relation) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : S' ≤ S) (r : ℕ → Matrix κ ι ℤ) (n : ℕ) :
    ∑ t ∈ Finset.range n, T.rel ((Z_F_property T S r t).map (r t)) ((Z_F_property T S' r t).map (r t)) ≤
      T.rel S S' := by
  rw [← telescoping_sum_equals_relation T hS hS' h r n]
  exact le_self_add

end spectral_character_approximation.arithmetic_geometry_heights.iterative_intersection_lifted_coefficients
