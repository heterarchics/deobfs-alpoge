import Proofs.schematization_data

namespace axiom_bundle

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain galois_stabilizer_arithmetic
variable {K F : field_structure_def}

structure refined_local_solution_data (X : proper_integral_group_object_galois_stabilizer_arithmetic K) where
  U : X.X.left.Opens
  t : Fin (dim X) → Γ(X.X.left, U)
  exp : ∀ σ : K →+* ℂ, ∃ u : (Fin (dim X) → ℂ) →+ valuation_ring_structure X σ, schematization_data t u

def kz_exponential_property : Prop := ∀ (K : field_structure_def) (X : proper_integral_group_object_galois_stabilizer_arithmetic K), Nonempty (refined_local_solution_data X)

def tangent_space_surjectivity_condition : Prop :=
  ∀ (K : field_structure_def) (X : proper_integral_group_object_galois_stabilizer_arithmetic K) (U : X.X.left.Opens) (t : Fin (dim X) → Γ(X.X.left, U))
    (σ : K →+* ℂ) (u : (Fin (dim X) → ℂ) →+ valuation_ring_structure X σ), schematization_data t u →
    DiscreteTopology u.ker ∧ Submodule.span ℝ (u.ker : Set (Fin (dim X) → ℂ)) = ⊤

def n_torsion_cardinality_formula : Prop :=
  ∀ (K : field_structure_def) (X : proper_integral_group_object_galois_stabilizer_arithmetic K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : K →+* Ω) (n : ℕ), n ≠ 0 →
    Nat.card (nsmulAddMonoidHom (α := valuation_ring_structure X i) n).ker = n ^ (2 * dim X)

end axiom_bundle
