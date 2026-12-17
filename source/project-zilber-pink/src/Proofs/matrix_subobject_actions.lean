module
public import Proofs.matroid_field_bridge

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ring_like_structure_on_relation) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def subobject_map_matrix (t : Matrix κ' κ O) (S : T.Sub (κ × D)) : T.Sub (κ' × D) := S.map (at_4 ω t)

def subobject_comap_matrix (t : Matrix κ' κ O) (S : T.Sub (κ' × D)) : T.Sub (κ × D) := S.preimage_2 (at_4 ω t)

def scalar_matrix_subobject_map [DecidableEq κ] (a : O) (S : T.Sub (κ × D)) : T.Sub (κ × D) :=
  subobject_map_matrix T ω (a • (1 : Matrix κ κ O)) S

def stable_under_scalars [DecidableEq κ] (S : T.Sub (κ × D)) : Prop := ∀ a : O, scalar_matrix_subobject_map T ω a S ≤ S

def equiv_permutation_matrix {α β : Type} [DecidableEq β] (e : α ≃ β) : Matrix β α ℤ := fun b a => if e a = b then 1 else 0

def telescoping_sequence (P : ℕ) (ε : ℕ → O) : Prop :=
  ∀ N : ℕ, ε N * ε N - ε N ∈ Ideal.span {(P : O) ^ N} ∧ ε (N + 1) - ε N ∈ Ideal.span {(P : O) ^ N}

def coherent_subobject_family (ε : ℕ → O) (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ], u κ ∈ T.C (κ × D) ∧ ∀ N : ℕ,
    u κ ⊔ T.nat_poly_bound_growth_bound_predicates N (T.o.pow (κ × D)) = scalar_matrix_subobject_map T ω (ε N) (T.o.pow (κ × D)) ⊔ T.nat_poly_bound_growth_bound_predicates N (T.o.pow (κ × D))

end additive_combinatorics_sieve.Field
