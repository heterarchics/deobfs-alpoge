module
public import Proofs.gaussian_theta_galois_equivariance
public import Proofs.gaussian_theta_ideals

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial NumberField

def matrix_trace_congruence_property : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      level_M_symplectic_condition M γ → symmetric_positive_definite_complex_matrix τ →
        extended_vanishing_ideal ℂ (RingHom.id ℂ) (numerator_block γ τ) M = extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M

def field_range_fix_property : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (x : ℂ),
    (∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → φ x = x) → x ∈ Set.range i

def ideal_map_comap_property : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (ι : Type) [Fintype ι]
    (I : Ideal (MvPolynomial ι ℂ)),
    (∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → ∀ P ∈ I, P.map (φ : ℂ →+* ℂ) ∈ I) →
      I ≤ Ideal.map (MvPolynomial.map i) (Ideal.comap (MvPolynomial.map i) I)

def implies_field_range_to_ideal : Prop :=
  field_range_fix_property → ideal_map_comap_property

def matrix_determinant_nonzero_mod : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → theta_series_zero_linear_term M τ ≠ 0

def implies_to_matrix_nonzero : Prop :=
  theta_constant_nonvanishing_reduction → matrix_determinant_nonzero_mod

def main_implication_chain_gaussian_theta_transformations_6 : Prop :=
  matrix_determinant_nonzero_mod →
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → twisted_period_equivalence g M hM) →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → equivalence_of_hermmitian_forms g M) →
    matrix_trace_congruence_property → ideal_map_comap_property → ideal_containment_for_large_multiples_gaussian_theta_transformations_3

end bounded_height_framework_2.gaussian_theta_transformations
