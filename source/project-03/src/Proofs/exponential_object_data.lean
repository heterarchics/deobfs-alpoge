import Proofs.schematization_data

namespace kz_exponential_property

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain galois_stabilizer_arithmetic
variable {K F : intermediate_field_Q_galois_stabilizer_arithmetic}

structure reduction_problem_data (X : proper_integral_group_object_galois_stabilizer_arithmetic K) where
  U : X.X.left.Opens
  t : Fin (dim X) → Γ(X.X.left, U)
  exp : ∀ σ : K →+* ℂ, ∃ u : (Fin (dim X) → ℂ) →+ tree_truncation_data X σ, schematization_data t u

def kz_exponential_property_2 : Prop := ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) (X : proper_integral_group_object_galois_stabilizer_arithmetic K), Nonempty (reduction_problem_data X)

def tangent_space_surjectivity_condition : Prop :=
  ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) (X : proper_integral_group_object_galois_stabilizer_arithmetic K) (U : X.X.left.Opens) (t : Fin (dim X) → Γ(X.X.left, U))
    (σ : K →+* ℂ) (u : (Fin (dim X) → ℂ) →+ tree_truncation_data X σ), schematization_data t u →
    DiscreteTopology u.ker ∧ Submodule.span ℝ (u.ker : Set (Fin (dim X) → ℂ)) = ⊤

def n_torsion_cardinality_formula : Prop :=
  ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) (X : proper_integral_group_object_galois_stabilizer_arithmetic K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : K →+* Ω) (n : ℕ), n ≠ 0 →
    Nat.card (nsmulAddMonoidHom (α := tree_truncation_data X i) n).ker = n ^ (2 * dim X)

end kz_exponential_property
