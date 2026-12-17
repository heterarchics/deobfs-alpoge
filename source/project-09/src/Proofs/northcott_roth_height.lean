module
public import Proofs.projective_nullstellensatz

@[expose] public section

noncomputable section

namespace bounded_height_framework.effective_nullstellensatz_projective

open NumberField Height Module MvPolynomial

def determinant_height_lower_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ)
    (g : MvPolynomial (Fin (r + 1)) F), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ s : auxiliary_polynomial_data_height_bound_growth_functions ρ, s.auxiliary_system_proves_collinearity g →
    ∀ n : ℕ, 0 < n → ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F),
      (∀ j, trivial_square_zero_spec ρ z (y j)) → eval z g ≠ 0 → wronskian_determinant_effective_nullstellensatz_projective z y ≠ 0 →
        (n + 1 + c) * logHeight z ≤ logHeight (wronskian_determinant_effective_nullstellensatz_projective z y) + C

def infinite_projective_height_bound_effective_nullstellensatz_projective_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (S : Set (Projectivization F (Fin (r + 1) → F))), S.Infinite →
    ∃ n : ℕ, 0 < n ∧ ∀ ε > (0 : ℝ), ∃ (C : ℝ) (S' : Set (Projectivization F (Fin (r + 1) → F))), S' ⊆ S ∧
      S'.Infinite ∧ ∀ P ∈ S', ∃ y : Fin n → Fin (r + 1) → F, wronskian_determinant_effective_nullstellensatz_projective P.rep y ≠ 0 ∧
        logHeight (wronskian_determinant_effective_nullstellensatz_projective P.rep y) ≤ (n + 1 + ε) * logHeight P.rep + C ∧
        ∀ (G : MvPolynomial (Fin (r + 1)) F) (e : ℕ), G.IsHomogeneous e → (∀ Q ∈ S, eval Q.rep G = 0) →
          ∀ j, ∑ l, y j l * eval P.rep (pderiv l G) = 0

def infinite_affine_height_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (b : Fin k) (T : Set (Fin k → F)), T.Infinite →
    (∀ z ∈ T, z b = 1 ∧ ∀ i, z i ≠ 0) →
    ∃ n : ℕ, 0 < n ∧ ∀ ε > (0 : ℝ), ∃ (C : ℝ) (T' : Set (Fin k → F)), T' ⊆ T ∧ T'.Infinite ∧
      ∀ z ∈ T', ∃ y : Fin n → Fin k → F, wronskian_determinant_effective_nullstellensatz_projective z y ≠ 0 ∧
        logHeight (wronskian_determinant_effective_nullstellensatz_projective z y) ≤ (n + 1 + ε) * logHeight z + C ∧
        ∀ G : MvPolynomial (Fin k) F, (∀ w ∈ T, eval w G = 0) → ∀ j, ∑ l, y j l * eval z (pderiv l G) = 0

def Northcott_finiteness : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (B : ℝ),
    {P : Projectivization F (Fin (r + 1) → F) | logHeight P.rep ≤ B}.Finite

def northcott_implies_roth : Prop := determinant_height_lower_bound → infinite_projective_height_bound_effective_nullstellensatz_projective_3 → Northcott_finiteness → projective_finiteness_of_solutions

def affine_to_projective_reduction : Prop := infinite_affine_height_bound → infinite_projective_height_bound_effective_nullstellensatz_projective_3

end bounded_height_framework.effective_nullstellensatz_projective
