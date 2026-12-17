import Proofs.wronskian_height_approximation

section

noncomputable section
namespace multivariate_polynomial_homogeneous.approximation_teichmuller
open NumberField Height Module diophantine_approximation_height_bounds MvPolynomial

structure pair_nonvanishing_indexed_family (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  nonzero_charzero : ∀ β, P.determinant_ratio (u β) ≠ 0

attribute [instance] pair_nonvanishing_indexed_family.fintype

def pair_log_height (P : Pair) {F : Type} [Field F] [NumberField F] (z : bounded_height_framework.V.ring_hom_extension_data P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

namespace pair_nonvanishing_indexed_family
variable {P : Pair} (𝒰 : pair_nonvanishing_indexed_family P)

abbrev witt_eval2_map_commute : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def pair_universe_to_key : 𝒰.witt_eval2_map_commute → P.K :=
  Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β => P.determinant_ratio (𝒰.u β))

end pair_nonvanishing_indexed_family

def log_height_one_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (y : Fin (M + 1) → F), y 0 = 1 →
    ∀ i, logHeight₁ (y i) ≤ logHeight y

def weighted_sum_height_bound : Prop :=
  ∀ (F B τ : Type) [Field F] [NumberField F] [Fintype B] (j : B → F) (u : B → τ → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B),
      bounded_height_framework.V.weighted_log_height j u a b ≤ ∑ β, logHeight₁ (j β)

def comparison_height_bound : Prop :=
  ∀ (F B B' τ τ' η : Type) [Field F] [NumberField F] [Finite B] [Finite B'] [Finite τ]
    [Fintype η] (j : B → F) (u : B → τ → F) (j' : B' → F) (u' : B' → τ' → F) (y : η → F) (ψ : F)
    (N : ℕ), ψ ≠ 0 → (∀ β, j β ≠ 0) → (∀ β i, u β i ≠ 0) →
    (∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ k, w (y k) ≤ μ) → ∀ β, ∃ β',
      (∀ i', ∃ i, u' β' i' = u β i) ∧ w (ψ * j β) ≤ N * μ * w (j' β') ∧
        (IsNonarchimedean w → w (ψ * j β) ≤ μ * w (j' β'))) →
    ∀ a b, ∃ a' b', bounded_height_framework.V.weighted_log_height j u a b ≤
      bounded_height_framework.V.weighted_log_height j' u' a' b' + finrank ℚ F * (N + ∑ k, ht (y k))

def ideal_ker_condition {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

end multivariate_polynomial_homogeneous.approximation_teichmuller
