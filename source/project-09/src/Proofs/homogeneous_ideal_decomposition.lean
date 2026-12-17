module
public import Proofs.sigma_ideal_polynomial_vars

@[expose] public section

noncomputable section

namespace bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

open MvPolynomial

def homogeneous_linear_system_property : Prop :=
  ∀ (K : Type) [Field K] (r n : ℕ) (z : Fin (r + 1) → K) (y : Fin n → Fin (r + 1) → K),
    (∀ p, (cross_difference_polynomial z y p).IsHomogeneous 1) ∧
      (wronskian_determinant_effective_nullstellensatz_projective z y ≠ 0 → ∀ j, (X j : MvPolynomial (Fin n) K) ∈ Submodule.span K (Set.range (cross_difference_polynomial z y)))

def determinant_transformation_law_sigma_ideal_homogeneous_decomposition_2 : Prop :=
  ∀ (K : Type) [CommRing K] (κ : Type) (n : ℕ) (z : κ → K) (y : Fin n → κ → K) (G : Matrix (Fin n) (Fin n) K)
    (c : Fin n → K) (I : Fin (n + 1) → κ),
    wronskian_determinant_effective_nullstellensatz_projective z (fun j => ∑ k, G j k • y k + c j • z) I = G.det * wronskian_determinant_effective_nullstellensatz_projective z y I

def homogeneous_decomposition_property_sigma_ideal_homogeneous_decomposition_2 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (α π : Type) (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K)
    (m N₀ : ℕ), 0 < m → (∀ e, (ω e).IsHomogeneous m) → (∀ p, (l p).IsHomogeneous 1) →
    (∀ j, (X j : MvPolynomial (Fin n) K) ∈ Submodule.span K (Set.range l)) →
    (∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous N₀ → q ∈ Ideal.span (Set.range ω)) →
    ∀ (a : ℕ) (q : MvPolynomial (Fin n) K), q.IsHomogeneous (N₀ + a * m) →
      q ∈ Submodule.span K (Set.range fun AB : (Fin a → α) × (Fin N₀ → π) => product_of_evaluations_sigma_ideal_homogeneous_decomposition ω l AB.1 AB.2)

def homogeneous_degree_multiple_in_ideal : Prop :=
  ∀ (K : Type) [Field K] (n k : ℕ) (J : Ideal (MvPolynomial (Fin n) K)), 0 < n → (∀ j, X j ^ k ∈ J) →
    ∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous (n * k) → q ∈ J

def noether_omission_property : Prop :=
  ∀ (K : Type) [Field K] (n N D : ℕ) (τ : Fin D → Fin n → ℤ), separation_property_sigma_ideal_homogeneous_decomposition K τ N →
    ∀ (β : Type) (e : β → MvPolynomial (Fin n) K), (∀ b, (e b).IsHomogeneous N) →
      (∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous N → q ∈ Submodule.span K (Set.range e)) →
      ∃ if_then_pick : Fin D → β, (evaluation_matrix_sigma_ideal_homogeneous_decomposition τ (e ∘ if_then_pick)).det ≠ 0

def tau_existence_for_degree : Prop :=
  ∀ n N : ℕ, ∃ (D : ℕ) (τ : Fin D → Fin n → ℤ), ∀ (K : Type) [Field K] [CharZero K], separation_property_sigma_ideal_homogeneous_decomposition K τ N

def determinant_transformation_law_sigma_ideal_homogeneous_decomposition_3 : Prop :=
  ∀ (K : Type) [Field K] (n N D : ℕ) (τ : Fin D → Fin n → ℤ), separation_property_sigma_ideal_homogeneous_decomposition K τ N →
    Module.finrank K (homogeneousSubmodule (Fin n) K N) = D ∧
      ∀ (G : Matrix (Fin n) (Fin n) K) (e : Fin D → MvPolynomial (Fin n) K), (∀ k, (e k).IsHomogeneous N) →
        (evaluation_matrix_sigma_ideal_homogeneous_decomposition τ fun k => subst G (e k)).det = LinearMap.det (subst_linear_map G N) * (evaluation_matrix_sigma_ideal_homogeneous_decomposition τ e).det

def linear_map_multiplicative_composition : Prop :=
  ∀ (K : Type) [Field K] (n N : ℕ) (G H : Matrix (Fin n) (Fin n) K),
    subst_linear_map (G * H) N = (subst_linear_map H N).comp (subst_linear_map G N)

def diagonal_determinant_power_formula : Prop :=
  ∀ (K : Type) [Field K] (n N : ℕ) (d : Fin n → K),
    LinearMap.det (subst_linear_map (Matrix.diagonal d) N) ^ n =
      (∏ i, d i) ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N))

def transvection_determinant_one : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (i j : Fin n) (c : K), i ≠ j →
    LinearMap.det (subst_linear_map (Matrix.transvection i j c) N) = 1

def general_determinant_power_formula : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (G : Matrix (Fin n) (Fin n) K),
    LinearMap.det (subst_linear_map G N) ^ n = G.det ^ (N * Module.finrank K (homogeneousSubmodule (Fin n) K N))

def determinant_formula_from_ingredients_sigma_ideal_homogeneous_decomposition_3 : Prop := linear_map_multiplicative_composition → diagonal_determinant_power_formula → transvection_determinant_one → general_determinant_power_formula

end bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition
