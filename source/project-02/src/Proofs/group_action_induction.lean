import Proofs.cocycle_artin_hasse

noncomputable section

open Set Filter Equiv

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system
open Order group_cocycle_and_valuation_axioms

section
variable {d D : ℕ} {V : Type} [DecidableEq V]

def transitivity_property (ε : Fin d → Sym2 V) : Prop := ∀ v w, ∃ n : ℕ, transport_vertex ε v (involution_of_finset .univ ^ n) = w

def derivation_extension_property_derivation_valuation_extension (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V) : Prop :=
  (∀ i, ε' (j i) = ε i ∧ ¬(ε i).IsDiag) ∧ ∀ p ∉ range j, (ε' p).IsDiag

end

def induction_scheme_resolution_approximation_system (P : ∀ {d D : ℕ} {V : Type} [DecidableEq V],
    (Fin (d + 2) ↪o Fin (D + 2)) → (Fin (d + 2) → Sym2 V) → (Fin (D + 2) → Sym2 V) → Prop) : Prop :=
  ∀ (d D : ℕ) (V : Type) [DecidableEq V] [Fintype V] (j : Fin (d + 2) ↪o Fin (D + 2)) (ε : Fin (d + 2) → Sym2 V) ε',
    derivation_extension_property_derivation_valuation_extension j ε ε' → P j ε ε'

def equivariance_property_resolution_approximation_system : Prop := induction_scheme_resolution_approximation_system fun {d D _} _ j ε ε' => ∃ (π : Order.involution_group (D + 2) →* Order.involution_group (d + 2))
  (σ : Order.involution_group (d + 2) →* Order.involution_group (D + 2)), (∀ i, π (gen (j i)) = gen i ∧ σ (gen i) = gen (j i)) ∧
  (∀ p ∉ range j, π (gen p) = 1) ∧ (∀ S, π (involution_of_finset S) = involution_of_finset {i | j i ∈ S}) ∧ ∀ v,
    (∀ g, transport_vertex ε v (π g) = transport_vertex ε' v g ∧ minimal_poly_product ε v (π g) = π (minimal_poly_product ε' v g)) ∧
    ∀ g, transport_vertex ε' v (σ g) = transport_vertex ε v g ∧ minimal_poly_product ε' v (σ g) = σ (minimal_poly_product ε v g)

def fixed_point_triviality : Prop := holds_free_lattice_evaluation fun ε => ∀ S v, (∀ i, ¬(ε i).IsDiag) → ring_like_structure_on_relation ε S v → ∀ g ∈ sub_2 S, transport_vertex ε v g = v → minimal_poly_product ε v g = 1

def separation_preservation : Prop := induction_scheme_resolution_approximation_system fun j ε ε' => ∀ S, (∀ v, ring_like_structure_on_relation ε {i | j i ∈ S} v) →
  (∀ p ∈ S, ∀ q ∈ S, p ∉ range j → q ∉ range j → ∀ v ∈ ε' p, ∀ g ∈ sub_2 S, transport_vertex ε' v g ∈ ε' q → p = q) → ∀ v, ring_like_structure_on_relation ε' S v

def diagonal_pair_obstruction : Prop := holds_free_lattice_evaluation fun ε => ∀ S v, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ε p = s(v, v) → ε q = s(v, v) → ¬ring_like_structure_on_relation ε S v

def column_monotonicity_transfer : Prop := induction_scheme_resolution_approximation_system fun j ε ε' => ∀ (col : _ → ℕ) v, transitivity_property ε → ¬ring_like_structure_on_relation ε .univ v → Monotone col →
  (∀ n t : ℕ, ¬twisted_all_steps_in_complement ε' .univ v (involution_of_finset .univ ^ n * involution_of_finset {p | col p ≤ t})) →
    (∀ n t : ℕ, ¬twisted_all_steps_in_complement ε .univ v (involution_of_finset .univ ^ n * involution_of_finset {i | col (j i) ≤ t})) ∧
      ∀ p ∉ range j, ∃ w, ¬ring_like_structure_on_relation ε {i | col (j i) = col p} w

def nonfixed_witness : Prop := holds_free_lattice_evaluation fun ε => ∀ S v, ¬ring_like_structure_on_relation ε S v → ∃ g ∈ sub_2 S, twisted_all_steps_in_complement ε S v g

def factorial_divisibility_implies_fixed : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.involution_group (d + 2))) (l : List (MulAut (Order.involution_group (d + 2)))), 0 < m →
  (Fintype.card V).factorial ∣ m → Monotone col → smooth_bump_function col m φ → (∀ ψ ∈ l, ∃ col', Monotone col' ∧ smooth_bump_function col' m ψ) →
    is_g_invariant_measurable (l.prod * φ) ε → ∀ i v, ring_like_structure_on_relation ε (transport_object col i) v

def conjugation_invariance_resolution_approximation_system : Prop := holds_free_lattice_evaluation fun ε => ∀ π φ ε', good_element_condition_growth_sequence_moments π φ → (∀ v i, transport_vertex ε' v (φ (gen i)) = rmk_dual (ε i) v) →
  (∀ i, (ε i).IsDiag → ∀ v ∈ ε i, minimal_poly_product ε' v (φ (gen i)) ≠ 1) → perm_preserves_agreement_sets φ ε ε'

def cocycle_existence : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  transitivity_property ε → ∃ c : {t // minimal_poly_product ε v t = t ∧ twisted_all_steps_in_complement ε .univ v t} → {t // minimal_poly_product ε v t = t ∧ twisted_all_steps_in_complement ε .univ v t} → ℝ, bounded_antisymmetric_cocycle c ∧
    (∀ s t t', t'.1 = minimal_poly_product ε v ((involution_of_finset .univ ^ Fintype.card V)⁻¹ * t.1 * involution_of_finset .univ ^ Fintype.card V) →
      c s t' = c s t + 1) ∧
    ∀ φ, perm_preserves_agreement_sets φ ε ε → ∀ s t s' t', s'.1 = minimal_poly_product ε v (φ s.1) → t'.1 = minimal_poly_product ε v (φ t.1) → c s' t' = c s t

def nonfixed_structure_existence : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  transitivity_property ε → ¬ring_like_structure_on_relation ε .univ v → Nonempty (cocycle_action_structure ε v)

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system
