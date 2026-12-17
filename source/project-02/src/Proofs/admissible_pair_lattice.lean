import Proofs.valuation_approximation_uniform
import Proofs.valuation_reduced_basis

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair

open Module IntermediateField
open scoped NNReal Classical

def independent_pair_structure {k F : Type} [Field k] [Field F] [Algebra k F] (U : Submodule k F) (E : divisor_data k F) : Prop :=
  U ≤ bounded_element_submodule k E ∧ ∀ P : valuation_subring_data_reduced_basis_valuation k F, ∃ u ∈ U, u ≠ 0 ∧ P.to_fin_conversion u = -E P

structure frame_pair_structure {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] (X : Frame k F)
    (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')) : Prop where
  genus_2 : genus_2 k F = g ∧ genus_2 k F' = g
  union_translated_tiles : IsEmpty (F ≃ₐ[k] F')
  le : U ≤ (X.R 2 0).prod (X'.R 2 0)
  inj : ∀ u ∈ U, u.1 = 0 ∨ u.2 = 0 → u = 0

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : finite_intermediate_fields L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)

def galois_invariant_weight (b : ring_hom_data L t) : ℝ := if ∀ c ∈ N.1, b.1 (σ c) = b.1 c then b.stdBasis_x N else 0

variable {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

def lattice_span_set (e : Fin r → V) : Set V := {v | ∃ g : Fin r → Ω, (∀ i, g i ∈ N.1) ∧ v = ∑ i, g i • e i}

structure admissible_pair_structure (j : V ≃+ V') (ν : ring_hom_data L t → V → ℝ≥0) (ν' : ring_hom_data L t → V' → ℝ≥0) (e : Fin r → V) : Prop where
  sieve_swap_invariance : ∃ c ∈ N.1, σ c ≠ c
  aeval_intertwining : ∀ (c : Ω) v, j (c • v) = σ c • j v
  conj : ∀ b b', b.row_op_closed_property σ b' → ∀ v, ν' b (j v) = ν b' v
  ind : LinearIndependent Ω e
  combined_axioms : admissible_norm ν (.span Ω (Set.range e))
  analytic_clear_denominator : number_field_p_adic_transfer N ν e
  value : ∀ b, ∀ v ∈ lattice_span_set N e, ∃ c ∈ N.1, ν b v = b.1 c

def pair_test_set (j : V ≃+ V') (ν : ring_hom_data L t → V → ℝ≥0) (ν' : ring_hom_data L t → V' → ℝ≥0) (e : Fin r → V) (b : ring_hom_data L t) :
    Set (V × V') :=
  {p | p.1 ∈ lattice_span_set N e ∧ p.2 = j p.1 ∧ ν b p.1 ≤ 1 ∧ ν' b p.2 ≤ 1} ∪
    {p | p.1 ∈ Submodule.span Ω (Set.range e) ∧ p.2 ∈ Submodule.span Ω (Set.range (j ∘ e)) ∧
      (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) ≤ Real.exp (-galois_invariant_weight N σ b)}

def pair_norm_function (j : V ≃+ V') (ν : ring_hom_data L t → V → ℝ≥0) (ν' : ring_hom_data L t → V' → ℝ≥0) (e : Fin r → V) (b : ring_hom_data L t) :
    V × V' → ℝ≥0 := norm_closure b.1 (pair_test_set N σ j ν ν' e b)

def both (Ω : Type) [Field Ω] [Module Ω V] [Module Ω V'] (j : V ≃+ V') (e : Fin r → V) : Submodule Ω (V × V') :=
  (Submodule.span Ω (Set.range e)).prod (.span Ω (Set.range (j ∘ e)))

def universal_predicate_over_admissible (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (_ : finite_intermediate_fields L t) (_ : Ω ≃ₐ[L⟮t⟯] Ω)
    (V V' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (r : ℕ) (_ : V ≃+ V')
    (_ : ring_hom_data L t → V → ℝ≥0) (_ : ring_hom_data L t → V' → ℝ≥0), (Fin r → V) → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t → ∀ (N : finite_intermediate_fields L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (V V' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (r : ℕ) (j : V ≃+ V') ν ν'
    (e : Fin r → V), admissible_pair_structure N σ j ν ν' e → p L Ω t N σ V V' r j ν ν' e

end bounded_height_framework.reduced_basis_valuation.Pair
