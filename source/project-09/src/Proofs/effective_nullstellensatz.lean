module
public import Proofs.homogeneous_ideal_decomposition

@[expose] public section

noncomputable section

namespace bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

open MvPolynomial

def homogeneity_property_sigma_ideal_homogeneous_decomposition : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (s : auxiliary_polynomial_data_height_bound_growth_functions ρ) (n : ℕ)
    (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (b : Fin (r + 1)) (a : Fin s.N),
    (eval_sigma_entry s z y b a).IsHomogeneous s.m

def coefficient_norm_nullstellensatz : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : auxiliary_polynomial_data_height_bound_growth_functions ρ), s.auxiliary_system_proves_collinearity g → ∀ (L : Type) [Field L] [Algebra F L] (n : ℕ) (z : Fin (r + 1) → L)
    (y : Fin n → Fin (r + 1) → L) (b : Fin (r + 1)) (t : Fin n → L), (∀ j, trivial_square_zero_spec ρ z (y j)) → aeval z g ≠ 0 →
    z b ≠ 0 → wronskian_determinant_effective_nullstellensatz_projective z y ≠ 0 → (∀ a, aeval (Sum.elim z (∑ j, t j • y j)) (s.σ a b) = 0) → t = 0

def radical_membership_property : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : auxiliary_polynomial_data_height_bound_growth_functions ρ), s.auxiliary_system_proves_collinearity g → ∀ (n : ℕ) (b : Fin (r + 1)) (j : Fin n) (I : Fin (n + 1) → Fin (r + 1)),
    quadratic_variable r j * rename Sum.inl g * constant_variable n b * wronskian_determinant_effective_nullstellensatz_projective (constant_variable n) linear_variable I ∈
      (sigma_ideal s n b).radical

def coefficient_vanishing_implies_radical_membership : Prop := coefficient_norm_nullstellensatz → radical_membership_property

def effective_nullstellensatz_sigma_ideal_homogeneous_decomposition : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (g : MvPolynomial (Fin (r + 1)) F)
    (s : auxiliary_polynomial_data_height_bound_growth_functions ρ) (n : ℕ), 0 < n →
    (∀ (b : Fin (r + 1)) (j : Fin n) (I : Fin (n + 1) → Fin (r + 1)),
      quadratic_variable r j * rename Sum.inl g * constant_variable n b * wronskian_determinant_effective_nullstellensatz_projective (constant_variable n) linear_variable I ∈
        (sigma_ideal s n b).radical) →
    ∃ N₀ : ℕ, ∀ (b : Fin (r + 1)) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F), (∀ j, trivial_square_zero_spec ρ z (y j)) →
      eval z g ≠ 0 → z b ≠ 0 → wronskian_determinant_effective_nullstellensatz_projective z y ≠ 0 → ∀ q : MvPolynomial (Fin n) F, q.IsHomogeneous N₀ →
        q ∈ Ideal.span (Set.range (eval_sigma_entry s z y b))

def height_bounds_and_field_lifts : Prop := homogeneous_degree_multiple_in_ideal → effective_nullstellensatz_sigma_ideal_homogeneous_decomposition

def linear_change_of_variables_compat : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (s : auxiliary_polynomial_data_height_bound_growth_functions ρ) (n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (G : Matrix (Fin n) (Fin n) F)
    (c : Fin n → F) (b : Fin (r + 1)), (∀ j, trivial_square_zero_spec ρ z (y j)) →
    (∀ a, eval_sigma_entry s z (fun j => ∑ k, G j k • y k + c j • z) b a = subst G.transpose (eval_sigma_entry s z y b a)) ∧
      ∀ p, cross_difference_polynomial z (fun j => ∑ k, G j k • y k + c j • z) p = subst G.transpose (cross_difference_polynomial z y p)

end bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition
