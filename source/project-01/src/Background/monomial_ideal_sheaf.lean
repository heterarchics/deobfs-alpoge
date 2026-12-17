import Mathlib

open AlgebraicGeometry CategoryTheory

universe u

namespace ideal_sheaf_smooth_resolution

variable {X : Scheme.{u}}

def monomial_ideal_sheaf (E : List X.IdealSheafData) (M : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι = ∏ i : Fin E.length, (E.get i).comap U.ι ^ a i

structure factorization_with_support_condition (E : List X.IdealSheafData) (I M N : X.IdealSheafData) :
    Prop where
  eq_mul : I = M * N
  support_subset_union_2 : (M.support : Set X) ⊆ ⋃ D ∈ E, (D.support : Set X)
  monomial : monomial_ideal_sheaf E M
  h_support_condition : ∀ D ∈ E, ∀ C : Set X, IsIrreducible C → C ⊆ (D.support : Set X) →
    (∀ C' : Set X, IsIrreducible C' → C' ⊆ (D.support : Set X) → C ⊆ C' → C' ⊆ C) →
    ¬ C ⊆ (N.support : Set X)

end ideal_sheaf_smooth_resolution
