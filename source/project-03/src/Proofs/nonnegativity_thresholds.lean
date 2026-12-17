module
public import Proofs.torsion_height_sign_consistency

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

def eventual_nonnegativity_property (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), bounded_recurrence_conditions k H a u →
    (∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, N k H ≤ m → 0 ≤ u m

def finite_nonnegativity_property (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), bounded_recurrence_conditions k H a u →
    (∀ m ≤ N k H, 0 ≤ u m) → ∀ m, 0 ≤ u m

def combined_threshold_property (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  infinite_place_bound_uniform A → uniform_discriminant_bound_height_and_lattice_definitions_3 C →
    eventual_nonnegativity_property (sup_bound_A_C_k_H A C) ∧ finite_nonnegativity_property (sup_bound_A_C_k_H_with_extra A C)

def computable_thresholds_existence_height_and_lattice_definitions_2 : Prop :=
  infinite_place_bound_computable → ∀ C : ℕ × ℕ → ℕ, Computable C → uniform_discriminant_bound_height_and_lattice_definitions_3 (fun n d => C (n, d)) →
    ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ eventual_nonnegativity_property N ∧
      finite_nonnegativity_property N'

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
