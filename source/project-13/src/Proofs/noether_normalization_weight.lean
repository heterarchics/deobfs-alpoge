import Mathlib

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support

def mv_poly_weight_bounded {σ R : Type} [CommSemiring R] (w : σ → ℕ) (Q : MvPolynomial σ R) (y : ℕ) : Prop :=
  ∀ a ∈ Q.support, weight w a ≤ y

def nested_poly_weight_bounded {σ φ K : Type} [Field K] (w : σ → ℕ) (u : φ → ℕ)
    (G : MvPolynomial φ (Polynomial (MvPolynomial σ K))) (y : ℕ) : Prop :=
  ∀ β i, ∀ a ∈ ((G.coeff β).coeff i).support, weight w a + weight u β ≤ y

def non_indep_bounded_is_small (L A : Type) [Field L] [CommRing A] [Algebra L A] (t : ℕ) : Prop :=
  ∀ v : Fin (t + 1) → A, ¬ AlgebraicIndependent L v

def noether_normalization_property : Prop :=
  ∀ (L σ : Type) [Field L] [Fintype σ], non_indep_bounded_is_small L (Polynomial (MvPolynomial σ L))
      (Fintype.card σ + 1)

def submodule_decomposition_property : Prop :=
  ∀ (K L A Y : Type) [Field K] [Infinite K] [Field L] [Algebra K L] [CommRing A] [Nontrivial A]
      [Algebra L A]
    [Algebra K A] [IsScalarTower K L A] [AddCommGroup Y] [Module K Y] (t : ℕ) (V : Submodule K A)
        (π : A →ₗ[K] Y),
    non_indep_bounded_is_small L A t → V.FG → Module.finrank K (V.map π) ≤ t →
    ∃ (V' : Submodule K A) (s : ℕ), V' ≤ V ∧ Module.finrank K V' ≤ t ∧ V'.map π = V.map π ∧
      Submodule.span L (V : Set A) ^ (s + 1) ≤
        Submodule.span L (V' : Set A) * Submodule.span L (V : Set A) ^ s ⊔ ⨆ j ≤ s,
            Submodule.span L (V : Set A) ^ j

def regular_sequence_weight_condition {φ B : Type} [CommRing B] (u a : φ → ℕ) (g : ℕ) (G : φ → MvPolynomial φ B) : Prop :=
  0 < g ∧ ∀ v, a v * u v = g ∧ ∀ β ∈ (G v - X v ^ a v).support, weight u β < g

def unique_reduced_form_mod_ideal_weighted_degree_support_3 : Prop :=
  ∀ (φ B : Type) [Fintype φ] [CommRing B] (u a : φ → ℕ) (g : ℕ) (G : φ → MvPolynomial φ B),
      regular_sequence_weight_condition u a g G →
    ∀ F : MvPolynomial φ B, ∃! R : MvPolynomial φ B,
      (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G)

def multivariate_weyl_mod_p_weighted_degree_support_3 : Prop :=
  ∀ (σ φ K : Type) [Fintype φ] [Field K] (w : σ → ℕ) (u a : φ → ℕ) (g y : ℕ)
    (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))),
    regular_sequence_weight_condition u a g G → (∀ v, nested_poly_weight_bounded w u (G v) g) → nested_poly_weight_bounded w u F y →
    ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧
        nested_poly_weight_bounded w u R y

structure bounded_weight_substitution {σ φ K : Type} [Field K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) : Prop where
  base : ∀ v ∉ Set.range f, τ (X v) = C (X v)
  lead : ∀ v, ∀ β ∈ (τ (X (f v)) - X v).support, weight (w ∘ f) β < w (f v)
  total : ∀ Q y, mv_poly_weight_bounded w Q y → ∀ β, ∀ a ∈ ((τ Q).coeff β).support,
      weight w a + weight (w ∘ f) β ≤ y

def shifted_polynomial_map {σ φ K : Type} [Field K] (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (Q : MvPolynomial σ K) : MvPolynomial φ (Polynomial (MvPolynomial σ K)) :=
  C Polynomial.X * MvPolynomial.map Polynomial.C (τ Q)

structure submodule_weight_setup {σ φ K : Type} [Field K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g : ℕ) : Prop where
  shift : bounded_weight_substitution w f τ
  fg : U.FG
  weighted_degree_le_add_subgroup : ∀ Q ∈ U, mv_poly_weight_bounded w Q γ
  lt : γ < g
  box : ∀ v, a v * w (f v) = g
  symmetric_approximation_existence : ∃ R ∈ Ideal.span (U : Set (MvPolynomial σ K)), R ≠ 0 ∧ R ∈ supported K (Set.range f)ᶜ

def submodule_ideal_membership : Prop :=
  ∀ (σ φ K : Type) [Fintype σ] [Fintype φ] [Field K] [Infinite K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g : ℕ), submodule_weight_setup w f τ U a γ g →
    ∃ f₀ ∈ U, ∃ (h : φ → MvPolynomial σ K) (M : Polynomial (MvPolynomial σ K)),
      (∀ v, h v ∈ U) ∧ M.leadingCoeff ≠ 0 ∧ M.leadingCoeff ∈ supported K (Set.range f)ᶜ ∧
      C M ∈ Ideal.span (insert (shifted_polynomial_map τ f₀) (Set.range fun v => X v ^ a v + shifted_polynomial_map τ (h v)))

def ideal_power_membership_weighted_degree_support : Prop :=
  ∀ (σ φ K : Type) [Fintype σ] [Fintype φ] [Field K] [Infinite K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g δ : ℕ) (J : Ideal (MvPolynomial σ K)), submodule_weight_setup w f τ U a γ g → δ < g →
    (∀ Q ∈ U, ∀ β, weight (w ∘ f) β ≤ δ → (τ Q).coeff β ∈ J) →
    ∃ R, R ≠ 0 ∧ R ∈ supported K (Set.range f)ᶜ ∧
        R ∈ J ^ {β : φ →₀ ℕ | weight (w ∘ f) β ≤ δ}.ncard ∧
      mv_poly_weight_bounded w R (γ * ∏ v, a v)

def reduction_map_structure : Prop :=
  ∀ (σ K : Type) [Fintype σ] [Field K] [Infinite K] (J : Ideal (MvPolynomial σ K)),
    ∃ (g : Fin (Fintype.card σ + 1) → MvPolynomial σ K) (s : ℕ), (∀ i, g i ∈ J) ∧
      ∀ j, J ^ (s + j) ≤ Ideal.span (Set.range g) ^ j

def ideal_power_factorization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (σ K : Type) [Fintype σ] [Field K] [IsAlgClosed K] [CharP K p]
      (w : σ → ℕ) (S : Set σ)
    (J : Ideal (MvPolynomial σ K)) (R : MvPolynomial σ K) (ρ c : ℕ), 0 < ρ → R ≠ 0 →
        R ∈ supported K S →
    R ∈ J ^ ρ → mv_poly_weight_bounded w R (c * ρ) →
    ∃ G, G ≠ 0 ∧ G ∈ supported K S ∧ G ∈ J ∧ mv_poly_weight_bounded w G ((Fintype.card σ + 2) * c)

def divisor_support_preservation_weighted_degree_support_3 : Prop :=
  ∀ (σ K : Type) [Field K] (S : Set σ) (F R : MvPolynomial σ K), R ≠ 0 → R ∈ supported K S → F ∣ R →
      F ∈ supported K S

def coprime_support_elimination_weighted_degree_support_2 : Prop :=
  ∀ (σ K : Type) [Fintype σ] [Field K] (S : Set σ) (y : σ) (F G : MvPolynomial σ K), Irreducible F →
    F ∈ supported K S → G ∈ supported K S → ¬ F ∣ G →
    ∃ H ∈ Ideal.span {F, G}, H ≠ 0 ∧ H ∈ supported K (S \ {y})

def main_implication_chain_one_weighted_degree_support : Prop := noether_normalization_property → submodule_decomposition_property → submodule_ideal_membership
def main_implication_chain_weighted_degree_support_4 : Prop := unique_reduced_form_mod_ideal_weighted_degree_support_3 → multivariate_weyl_mod_p_weighted_degree_support_3 → divisor_support_preservation_weighted_degree_support_3 → submodule_ideal_membership →
    ideal_power_membership_weighted_degree_support
def bound_and_degree_monotonicity : Prop := noether_normalization_property → submodule_decomposition_property → reduction_map_structure
def ideal_power_implies_weight_descent_weighted_degree_support_2 : Prop := reduction_map_structure → ideal_power_factorization

end bounded_height_framework.weighted_degree_support
