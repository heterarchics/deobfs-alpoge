module
public import Proofs.bounded_composition_norm
public import Proofs.homogeneous_ideal_decomposition

@[expose] public section

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development

open MvPolynomial Module Height effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

def linear_independent_determinant_nonzero : Prop :=
  ∀ (K : Type) [Field K] (κ : Type) [Fintype κ] (q : ℕ) (z : κ → K) (y : Fin q → κ → K),
    (∀ p, (cross_difference_polynomial z y p).IsHomogeneous 1) ∧
      (LinearIndependent K (Fin.cons z y : Fin (q + 1) → κ → K) →
        ∀ j, (X j : MvPolynomial (Fin q) K) ∈ Submodule.span K (Set.range (cross_difference_polynomial z y)))

def radical_ideal_variables : Prop :=
  ∀ (K : Type) [Field K] (q m : ℕ) (α : Type) [Finite α] (ω : α → MvPolynomial (Fin q) K),
    (∀ a, (ω a).IsHomogeneous m) → (∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (ω a) = 0) → t = 0) →
    ∃ N₀ : ℕ, ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N₀ → g ∈ Ideal.span (Set.range ω)

def homogeneous_spanning_set_has_nonsingular_submatrix_main_development_3 : Prop :=
  ∀ (K : Type) [Field K] (q N : ℕ) (β : Type) (e : β → MvPolynomial (Fin q) K), (∀ b, (e b).IsHomogeneous N) →
    (∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ Submodule.span K (Set.range e)) →
    ∃ if_then_pick : bounded_composition_main_development q N → β, (mv_polynomial_coefficient_matrix (e ∘ if_then_pick)).det ≠ 0

def homogeneous_submodule_coefficient_map : Prop :=
  ∀ (K : Type) [Field K] (q N : ℕ), finrank K (homogeneousSubmodule (Fin q) K N) = Fintype.card (bounded_composition_main_development q N) ∧
    ∀ (G : Matrix (Fin q) (Fin q) K) (e : bounded_composition_main_development q N → MvPolynomial (Fin q) K), (∀ k, (e k).IsHomogeneous N) →
      (mv_polynomial_coefficient_matrix fun k => subst G (e k)).det = LinearMap.det (subst_linear_map G N) * (mv_polynomial_coefficient_matrix e).det

def determinant_absolute_value_bound_main_development_3 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (q N : ℕ) (e : bounded_composition_main_development q N → MvPolynomial (Fin q) K),
    v (mv_polynomial_coefficient_matrix e).det ≤ ∏ k, sum_natAbs_coeffs v (e k) ∧
      (IsNonarchimedean v → v (mv_polynomial_coefficient_matrix e).det ≤ ∏ k, linf_norm_polynomial v (e k))

def product_gauss_norm_bound : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (σ α : Type) (s : Finset α) (f : α → MvPolynomial σ K),
    sum_natAbs_coeffs v (∏ i ∈ s, f i) ≤ ∏ i ∈ s, sum_natAbs_coeffs v (f i) ∧
      (IsNonarchimedean v → linf_norm_polynomial v (∏ i ∈ s, f i) ≤ ∏ i ∈ s, linf_norm_polynomial v (f i))

def resultant_gauss_norm_bound : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (κ : Type) (q : ℕ) (z : κ → K) (y : Fin q → κ → K) (b : κ),
    (∀ l, v (z l) ≤ v (z b)) → (∀ j l, v (y j l) ≤ v (z b)) → ∀ p,
      sum_natAbs_coeffs v (cross_difference_polynomial z y p) ≤ 2 * q * v (z b) ^ 2 ∧
        (IsNonarchimedean v → linf_norm_polynomial v (cross_difference_polynomial z y p) ≤ v (z b) ^ 2)

def siegel_lemma_style_bound : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (κ : Type) [Fintype κ] (q : ℕ) (z : κ → K) (y : Fin q → κ → K)
    (μ : κ → K) (b : κ), LinearIndependent K (Fin.cons z y : Fin (q + 1) → κ → K) → (∀ l, μ l ≠ 0) → μ b = z b →
    ∃ (G : Matrix (Fin q) (Fin q) K) (c : Fin q → K), (∀ j l, v (∑ k, G j k * y k l + c j * z l) ≤ v (μ l)) ∧
      1 ≤ v G.det * ⨆ I : Fin (q + 1) → κ, v (effective_nullstellensatz_projective.wronskian_determinant_effective_nullstellensatz_projective z y I) / ∏ t, v (μ (I t))

def product_absolute_values_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (L : ℝ) (α β γ δ₁ δ₂ δ₃ : ℕ) (ι κ₁ κ₂ κ₃ : Type) [Fintype ι] [Fintype κ₁]
    [Fintype κ₂] [Fintype κ₃] (u w : F) (Z : ι → F) (P₁ : κ₁ → F) (P₂ : κ₂ → F) (P₃ : κ₃ → F), 1 ≤ L → u ≠ 0 →
    w ≠ 0 → Z ≠ 0 →
    (∀ v ∈ AdmissibleAbsValues.archAbsVal (K := F), v u ^ α * (⨆ i, v (Z i)) ^ β ≤
      L * v w ^ γ * (⨆ i, v (P₁ i)) ^ δ₁ * (⨆ i, v (P₂ i)) ^ δ₂ * (⨆ i, v (P₃ i)) ^ δ₃) →
    (∀ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := F), v u ^ α * (⨆ i, v (Z i)) ^ β ≤
      v w ^ γ * (⨆ i, v (P₁ i)) ^ δ₁ * (⨆ i, v (P₂ i)) ^ δ₂ * (⨆ i, v (P₃ i)) ^ δ₃) →
    β * logHeight Z ≤ δ₁ * logHeight P₁ + δ₂ * logHeight P₂ + δ₃ * logHeight P₃ + finrank ℚ F * Real.log L

def finite_places_bijection : Prop :=
  ∀ (q k m N₀ : ℕ) (h S K₁ K₂ : ℝ), 0 < m →
    (∀ a : ℕ, 0 < a → ((q + 1 : ℝ) + q * ((a * k : ℝ) - 2 * N₀) / (N₀ + a * m)) * h ≤
      S + q * a / (N₀ + a * m) * K₁ + q * N₀ / (N₀ + a * m) * K₂) →
    (q + 1 + q * k / m : ℝ) * h ≤ S + q / m * K₁

def lift_growth_iteration : Prop :=
  ∀ n q m : ℕ, 0 < m → q ≤ n → m ≤ n → (q / m : ℝ) * Real.log ((2 * n + 1) ^ (2 * n) * q ^ m) ≤ 8 * (n + 1) ^ 3

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development
