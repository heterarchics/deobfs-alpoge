import Proofs.galois_stabilizer_arithmetic_2

namespace galois_stabilizer_arithmetic

open CategoryTheory AlgebraicGeometry MonObj Polynomial
section
variable {F Ω : Type} [Field F] [Field Ω] {p : ℕ} [Fact p.Prime]

def derivation_extension_data (e : Ω →+* PadicAlgCl p) (q : ℕ) (ψ : RingAut Ω) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (ψ z - z ^ q)‖ < 1

def proper_integral_group_object_galois_stabilizer_arithmetic.euler_product_convergence (A : proper_integral_group_object_galois_stabilizer_arithmetic F) (i : F →+* Ω) (e : Ω →+* PadicAlgCl p) (N : ℕ) : Prop :=
  ∀ ψ ∈ stabilizer_of_fixed_point (Set.range i), derivation_extension_data e 1 ψ → ∀ P : A.family_of_points i, P ^ N = 1 → row_op_closed_property ψ P P

end

def uniform_torsion_fixed_property_galois_stabilizer_arithmetic_2 : Prop :=
  ∀ (M : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField M] (A : proper_integral_group_object_galois_stabilizer_arithmetic M), ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p), m < p → ∀ N : ℕ, N.Coprime p → A.euler_product_convergence (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic) e N

end galois_stabilizer_arithmetic
