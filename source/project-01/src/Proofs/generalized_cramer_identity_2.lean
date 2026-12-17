module
public import Proofs.cone_lift_height

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.valuation_subring_approximation_4

open MvPolynomial Matrix bounded_height_framework_2.V.primcodable_structure

def submatrix_from_sigma {R Q : Type} [CommRing R] {g k : ℕ} (A : Fin g → Q → R) (col : Fin k → Q)
    (σ : Fin (g - k) ⊕ Fin k ≃ Fin g) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => A (σ (.inr i)) (col j)

def cofactor_expansion_entry {R Q : Type} [CommRing R] {g k : ℕ} (A : Fin g → Q → R) (col : Fin k → Q)
    (σ : Fin (g - k) ⊕ Fin k ≃ Fin g) (i : Fin (g - k)) (j : Fin g) : R :=
  Sum.elim (fun i' => if i = i' then (submatrix_from_sigma A col σ).det else 0)
    (fun s => -(((fun t => A (σ (.inl i)) (col t)) ᵥ* (submatrix_from_sigma A col σ).adjugate) s)) (σ.symm j)

def generalized_cramer_identity_cone_polynomials_valuations_3 : Prop :=
  ∀ (K Q E : Type) [Field K] (g k : ℕ) (A : Fin g → Q → K) (C : E → Fin g → K) (E₀ : Fin g → E) (P : K)
    (col : Fin k → Q), P ≠ 0 → (∀ i j, C (E₀ i) j = if i = j then P else 0) →
    maximal_nonvanishing_column (fun e q => P⁻¹ * ∑ j, C e j * A j q) col →
    k ≤ g ∧ ∃ σ : Fin (g - k) ⊕ Fin k ≃ Fin g, (submatrix_from_sigma A col σ).det ≠ 0 ∧
      (∀ i q, ∑ j, cofactor_expansion_entry A col σ i j * A j q = 0) ∧
      ∀ I : Fin k → E, (submatrix_from_sigma A col σ).det ^ (g - k) *
          (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)).det =
        (submatrix_from_sigma A col σ).det *
          (Matrix.of fun a b => Sum.elim (cofactor_expansion_entry A col σ) (fun i => C (I i)) a (σ b)).det

def rational_function_evaluation_preservation_cone_polynomials_valuations_3 : Prop :=
  ∀ (ι J K F : Type) [Fintype J] [Field K] [Field F] (w : ι → K) (x : ι → F) (a b : J → MvPolynomial ι ℤ),
    zero_preserving_map w x → (∀ j, aeval w (b j) ≠ 0) → (∀ j, aeval x (b j) ≠ 0) →
      zero_preserving_map (Sum.elim w fun j => aeval w (a j) / aeval w (b j))
        (Sum.elim x fun j => aeval x (a j) / aeval x (b j))

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.valuation_subring_approximation_4
