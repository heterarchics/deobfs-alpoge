module
public import Proofs.transcendence_wronskian_heights

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_algebraic_independence
open NumberField Height Module diophantine_approximation_height_bounds MvPolynomial

structure pair_nonvanishing_indexed_family (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  nonzero_charzero : ∀ β, P.determinant_ratio (u β) ≠ 0

attribute [instance] pair_nonvanishing_indexed_family.fintype

def loc_scale (P : Pair) {F : Type} [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

def vanishing_with_nonvanishing_polynomial {γ σ L : Type} [CommRing L] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ)
    (c : γ → L) (v : σ → L) : Prop :=
  (∀ f ∈ I, aeval (Sum.elim c v) f = 0) ∧ aeval (Sum.elim c v) h ≠ 0

def bounded_algebraic_independence_condition {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ) (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (c : γ → L) (v : σ → L), vanishing_with_nonvanishing_polynomial I h c v →
    ∀ T : Fin s → σ, ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (v ∘ T)

def valuation_dominance_condition_main_multivariable_approximation {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

namespace pair_nonvanishing_indexed_family
variable {P : Pair} (𝒰 : pair_nonvanishing_indexed_family P)

abbrev witt_eval2_map_commute : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def gen : 𝒰.witt_eval2_map_commute → P.K := Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β => P.determinant_ratio (𝒰.u β))

def height_bound_condition_height_bound_generator_system (ε ρ : ℝ) {F : Type} [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 P.K F) : Prop :=
  1 + Real.log |(discr F : ℝ)| ≤ ρ * loc_scale P z ∧ ∃ a b, ε * logHeight (fun i => z.val (P.x i)) <
    height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (P.determinant_ratio (𝒰.u β))) (fun β i => z.val (𝒰.u β i)) a b

def ideal_height_property (𝒟 : Set ℕ) (ε : ℝ) {γ : Type} (I : Ideal (MvPolynomial (γ ⊕ 𝒰.witt_eval2_map_commute) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.witt_eval2_map_commute) ℤ) : Prop :=
  ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (z : valuation_data_diophantine_approximation_framework_2 P.K F) (c : γ → F), (∀ g ∈ G, g ∈ z.A) → (∀ j, ht (c j) ≤ ρ * loc_scale P z) →
      vanishing_with_nonvanishing_polynomial I h c (fun i => z.val (𝒰.gen i)) → ¬ 𝒰.height_bound_condition_height_bound_generator_system ε ρ z

def ideal_degree_implication (𝒟 : Set ℕ) (ε : ℝ) (s : ℕ) : Prop :=
  ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.witt_eval2_map_commute) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.witt_eval2_map_commute) ℤ),
    bounded_algebraic_independence_condition I h s → 𝒰.ideal_height_property 𝒟 ε I h
end pair_nonvanishing_indexed_family

def adjoin_height_bound : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) [Fintype τ] (y : τ → K) (E : Finset K),
  (∀ f ∈ E, f ∈ IntermediateField.adjoin ℚ (Set.range y)) → ∃ (G : Finset K) (C : ℝ), 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 K F), (∀ g ∈ G, g ∈ z.A) →
      ∀ f ∈ E, ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i)))

def logheight_one_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (y : Fin (M + 1) → F), y 0 = 1 →
  ∀ i, logHeight₁ (y i) ≤ logHeight y

def weighted_height_sum_bound_height_bound_algebraic_independence_2 : Prop := ∀ (F B τ : Type) [Field F] [NumberField F] [Fintype B] (j : B → F) (u : B → τ → F)
  (a : InfinitePlace F → B) (b : FinitePlace F → B), height_sum_diophantine_approximation_framework_2_2 j u a b ≤ ∑ β, logHeight₁ (j β)

def height_comparison_inequality_height_bound_algebraic_independence : Prop := ∀ (F B B' τ τ' η : Type) [Field F] [NumberField F] [Finite B] [Finite B'] [Finite τ]
  [Fintype η] (j : B → F) (u : B → τ → F) (j' : B' → F) (u' : B' → τ' → F) (y : η → F) (ψ : F) (N : ℕ),
  ψ ≠ 0 → (∀ β, j β ≠ 0) → (∀ β i, u β i ≠ 0) →
  (∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ k, w (y k) ≤ μ) → ∀ β, ∃ β', (∀ i', ∃ i, u' β' i' = u β i) ∧
    w (ψ * j β) ≤ N * μ * w (j' β') ∧ (IsNonarchimedean w → w (ψ * j β) ≤ μ * w (j' β'))) →
  ∀ a b, ∃ a' b', height_sum_diophantine_approximation_framework_2_2 j u a b ≤ height_sum_diophantine_approximation_framework_2_2 j' u' a' b' + finrank ℚ F * (N + ∑ k, ht (y k))

def specialization_extension_height_bound_algebraic_independence_3 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) (v : τ → K),
  IntermediateField.adjoin ℚ (Set.range v) = ⊤ → ∀ G : Finset K, ∃ h : MvPolynomial τ ℤ, aeval v h ≠ 0 ∧
    ∀ (F : Type) [Field F] (v' : τ → F), (∀ f : MvPolynomial τ ℤ, aeval v f = 0 → aeval v' f = 0) → aeval v' h ≠ 0 →
      ∃ z : valuation_data_diophantine_approximation_framework_2 K F, (∀ g ∈ G, g ∈ z.A) ∧ ∀ i, z.val (v i) = v' i

def algebraicity_preservation : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ τ' : Type) [Finite τ] (v : τ → K) (T : τ' → τ),
  (∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v ∘ T))) (v i)) →
    ∃ h : MvPolynomial τ ℤ, aeval v h ≠ 0 ∧ ∀ (L : Type) [Field L] [CharZero L] (v' : τ → L),
      (∀ f : MvPolynomial τ ℤ, aeval v f = 0 → aeval v' f = 0) → aeval v' h ≠ 0 →
        ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v' ∘ T))) (v' i)

def algebraic_dependence_transfer_height_bound_algebraic_independence : Prop := ∀ (κ L : Type) [Field κ] [Field L] [Algebra κ L] (s : ℕ) (t y : Fin s → L),
  ¬ AlgebraicIndependent κ t → (∀ i, IsAlgebraic (IntermediateField.adjoin κ (Set.range t)) (y i)) →
    ¬ AlgebraicIndependent κ y

def prime_ideal_specialization : Prop := ∀ (K₀ : Type) [Field K₀] [CharZero K₀] (γ σ : Type) [Finite γ] [Finite σ] (e : σ → K₀),
  IntermediateField.adjoin ℚ (Set.range e) = ⊤ → ∀ I : Ideal (MvPolynomial (γ ⊕ σ) ℤ), I.IsPrime → valuation_dominance_condition_main_multivariable_approximation I e →
    ∃ (X : transcendence_data_diophantine_approximation_framework_2) (c : γ → X.K) (ι : K₀ →+* X.K) (T : Fin X.s → σ),
      X.κ = IntermediateField.adjoin ℚ (Set.range c) ∧ X.T = ι ∘ e ∘ T ∧
      IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ e))) = ⊤ ∧
      ∀ f, aeval (Sum.elim c (ι ∘ e)) f = 0 ↔ f ∈ I

def auxiliary_height_bound_property_height_bound_algebraic_independence (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : pair_nonvanishing_indexed_family P), ∀ ε > (0 : ℝ), ∀ (γ : Type) [Fintype γ]
  (X : transcendence_data_diophantine_approximation_framework_2) (c : γ → X.K) (ι : P.K →+* X.K) (T₀ : Fin X.s → P.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = ι ∘ T₀ →
  IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen))) = ⊤ →
    ∃ (G₀ : Finset P.K) (G : Finset X.K) (e : ℕ), ∀ d ∈ 𝒟, ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z₀ : valuation_data_diophantine_approximation_framework_2 P.K F) (z : valuation_data_diophantine_approximation_framework_2 X.K F),
        (∀ g ∈ G₀, g ∈ z₀.A) → (∀ g ∈ G, g ∈ z.A) → (∀ i, z.val (ι (𝒰.gen i)) = z₀.val (𝒰.gen i)) →
        (∀ j, ht (z.val (c j)) ≤ ρ * loc_scale P z₀) → 𝒰.height_bound_condition_height_bound_generator_system ε ρ z₀ →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ η * loc_scale P z₀) ∧
            eval (fun i => z.val (X.T i)) H = 0

def degree_increment_property_height_bound_algebraic_independence (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : pair_nonvanishing_indexed_family P), ∀ ε > (0 : ℝ), ∀ s : ℕ,
  𝒰.ideal_degree_implication 𝒟 ε s → ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.witt_eval2_map_commute) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.witt_eval2_map_commute) ℤ), I.IsPrime → valuation_dominance_condition_main_multivariable_approximation I 𝒰.gen → h ∉ I → bounded_algebraic_independence_condition I h (s + 1) →
      ∃ h' ∉ I, 𝒰.ideal_height_property 𝒟 ε I h'

def uniform_approximation_property_height_bound_algebraic_independence (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : pair_nonvanishing_indexed_family P), ∀ ε > (0 : ℝ), ∀ s : ℕ, 𝒰.ideal_degree_implication 𝒟 ε s

def main_implication_height_bound_algebraic_independence : Prop := dual_exists → prime_ideal_specialization

def first_chain_implication : Prop := adjoin_height_bound → logheight_one_bound → height_comparison_inequality_height_bound_algebraic_independence → gamma_sequence_quadratic_weight →
  ∀ 𝒟, matrix_word_data 𝒟 → auxiliary_height_bound_property_height_bound_algebraic_independence 𝒟

def second_chain_implication : Prop := specialization_extension_height_bound_algebraic_independence_3 → algebraicity_preservation → algebraic_dependence_transfer_height_bound_algebraic_independence → prime_ideal_specialization →
  ∀ 𝒟, auxiliary_height_bound_property_height_bound_algebraic_independence 𝒟 → degree_increment_property_height_bound_algebraic_independence 𝒟

def third_chain_implication : Prop := ∀ 𝒟, degree_increment_property_height_bound_algebraic_independence 𝒟 → uniform_approximation_property_height_bound_algebraic_independence 𝒟

def final_bound_implication : Prop := adjoin_height_bound → logheight_one_bound → weighted_height_sum_bound_height_bound_algebraic_independence_2 →
  ∀ 𝒟, uniform_approximation_property_height_bound_algebraic_independence 𝒟 → height_upper_bound_property_diophantine_approximation_framework_2 𝒟 fun C L => C * (1 + L)

theorem main_theorem_assembly_height_bound_algebraic_independence (bounded_degree_polynomial_representation_height_integrality_etal : adjoin_height_bound) (coordinate : logheight_one_bound) (le : weighted_height_sum_bound_height_bound_algebraic_independence_2)
    (compare : height_comparison_inequality_height_bound_algebraic_independence) (point : specialization_extension_height_bound_algebraic_independence_3) (instance_construction_discriminant_height_main : algebraicity_preservation)
    (exchange : algebraic_dependence_transfer_height_bound_algebraic_independence) (generic_matrix_determinant_polynomials_and_computability : main_implication_height_bound_algebraic_independence) (relation : first_chain_implication)
    (part : second_chain_implication) (all : third_chain_implication) (final : final_bound_implication) : iterated_growth_contradiction :=
  fun dual contraction 𝒟 gate => final bounded_degree_polynomial_representation_height_integrality_etal coordinate le 𝒟 (all 𝒟
    (part point instance_construction_discriminant_height_main exchange (generic_matrix_determinant_polynomials_and_computability dual) 𝒟 (relation bounded_degree_polynomial_representation_height_integrality_etal coordinate compare contraction 𝒟 gate)))

end bounded_height_framework.V.height_bound_algebraic_independence
