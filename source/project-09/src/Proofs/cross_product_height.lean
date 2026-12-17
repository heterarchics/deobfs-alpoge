import Proofs.growth_tower_bounds

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_theorems_and_valuation_conditions

open NumberField Height MvPolynomial Module

def row_add_scaled {F : Type} [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (p : Fin 3 × Fin 3) :
    MvPolynomial (Fin 3) F :=
  pderiv p.1 G * (if p.1 ∈ Λ then X p.1 else 1) * X p.2 ^ (Λ.erase p.1).card

def linear_combination_kernel_rank : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z : Fin 3 → F) (q : ℕ)
    (y : Fin q → Fin 3 → F), G.IsHomogeneous N → non_degeneracy_on_finset Λ G → eval z G = 0 →
    (∀ j, busemann_retraction_structure (fun _ : Unit => G) z (y j)) → LinearIndependent F (Fin.cons z y : Fin (q + 1) → Fin 3 → F) →
    q ≤ 1

def gradient_orthogonality_properties : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z y : Fin 3 → F),
    G.IsHomogeneous N → non_degeneracy_on_finset Λ G → eval z G = 0 → busemann_retraction_structure (fun _ : Unit => G) z y →
    LinearIndependent F ![z, y] → ∃ c : F, c ≠ 0 ∧ crossProduct z y = c • fun i => eval z (pderiv i G)

def homogeneous_polynomial_euler_identity : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [CharZero F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F), 0 < N →
    G.IsHomogeneous N → non_degeneracy_on_finset Λ G → (∀ p, (row_add_scaled Λ G p).IsHomogeneous (N - 1 + Λ.card)) ∧
      ∀ t : Fin 3 → AlgebraicClosure F, (∀ p, aeval t (row_add_scaled Λ G p) = 0) → t = 0

def log_height_bound_cross_product : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z y : Fin 3 → F) (c : F),
    c ≠ 0 → (∀ l ∈ Λ, z l ≠ 0) → crossProduct z y = c • (fun i => eval z (pderiv i G)) →
    logHeight (fun p => eval z (row_add_scaled Λ G p)) ≤ auxiliary_log_height_bound (Λ : Set (Fin 3)) z (fun _ : Fin 1 => y)

def degree_of_modified_derivatives_bound : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F), 0 < N →
    G.IsHomogeneous N → log_height_of_polynomial_family (row_add_scaled Λ G) ≤ log_height_of_polynomial_family (fun _ : Unit => G) + finrank ℚ F * Real.log N

def homogeneous_vanishing_height_bounds_2 : Prop :=
  homogeneous_evaluation_height_bound → linear_combination_kernel_rank → gradient_orthogonality_properties → homogeneous_polynomial_euler_identity → log_height_bound_cross_product → degree_of_modified_derivatives_bound → three_variable_height_bound

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_theorems_and_valuation_conditions
