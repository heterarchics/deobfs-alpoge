import Proofs.scheme_evaluation_independence
import Proofs.scheme_height_counting
import Proofs.kappa_component_bounds
import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

set_option linter.unusedVariables false

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K) {n : ℕ}
  (B : Fin n → Subalgebra O K) (θ : Fin n → K) (ch : ValuationSubring K → Fin n)

def derivative_product : Ideal (∀ i, B i) := Ideal.pi fun i => Ideal.span {c : B i | ∃ b ∈ B i, (c : K) = d b / θ i}

def approximation_condition_scheme_theoretic_main [IsDiscreteValuationRing O] (s : ℝ) : Prop := (∀ i, affine_chart_data_scheme_theoretic_main O d (B i) (θ i)) ∧
  (∀ W, weighted_homogeneous_support_condition O W → (B (ch W) : Set K) ⊆ W) ∧ ∃ (P : Type) (_ : Finite P)
    (ev : P → (∀ i, B i) →+* AlgebraicClosure (ResidueField O)) (m : P → ℕ), scheme_data_structure O (derivative_product O d B θ) ev m s ∧
      ∀ h : ∀ i, B i, (∀ p, ev p h = 0) → divisibility_at_point O d B θ ch fun i => h i

end

def geometric_pullback_property : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (O : ValuationSubring F)
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] (i : C.X ⟶ 𝒳), O ≠ ⊤ → GeometricallyReduced t →
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (section_ring_hom t a) = algebraMap F C.field a) ∧ ∀ d : Derivation F C.field C.field, d ≠ 0 →
      ∀ U θ, derivation_condition_on_open t U θ → ∃ B θ', affine_chart_data_scheme_theoretic_main O d B θ' ∧ (B : Set C.field) = e '' degree_submodule U ∧
        (∀ y ∈ U, (t.stalkMap y).hom.FormallySmooth → ∃ b ∈ degree_submodule U, regular_and_invertible y (e.symm (d (e b) / θ'))) ∧
        ∀ b ∈ degree_submodule U, D (Base t) _ b = e.symm (d (e b) / θ') • θ

def dvring_approximation_existence : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (s : ℝ) (d : Derivation F C.field C.field), O ≠ ⊤ → d ≠ 0 → scheme_height_bound_property C O s →
    ∃ (n : ℕ) (B : Fin n → _) (θ : _) (ch : _), approximation_condition_scheme_theoretic_main O d B θ ch s

def linear_independence_bound_property_scheme_theoretic_main : Prop := holds_for_all_nontrivial_derivations fun {F K} _ _ _ _ O d => ∀ [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ ch
  (s : ℝ) (N : ℕ → ℕ), approximation_condition_scheme_theoretic_main O d B θ ch s → (∀ w ≥ 2, ∃ e : Fin (N w) → K, LinearIndependent F e ∧
    ∀ φ, is_wth_power_form d w φ ↔ φ ∈ Submodule.span F (.range e)) → ∃ (ν : ℕ) (m : ℕ → ℕ) (G : ∀ w, Fin (N w) → K), ν ≤ N 2 ∧
    (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧ (∀ w ≥ 2, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 O d B θ w (G w)) ∧
    (∀ j : Fin (N 2), ν ≤ j → divisibility_at_point O d B θ ch fun i => G 2 j / θ i ^ 2) ∧ ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ →
      (∀ i i' l, ∃ y : Fin (N (2 * n₀ + n₁ + 1)) → O, (G n₀ i * d (G n₀ i') - G n₀ i' * d (G n₀ i)) * G n₁ l =
        ∑ j, (y j : F) • G _ j ∧ ∀ j : Fin _, j.1 < ν → y j ∈ maximalIdeal O ^ m j.1) ∧
      ∀ (i : Fin (N 2)) l, ∃ y : Fin (N (2 * n₀ + n₁ + 1)) → O, G 2 i * G (2 * n₀ + n₁ - 1) l =
        ∑ j, (y j : F) • G _ j ∧ ∀ j : Fin _, ν ≤ i.1 → j.1 < ν → y j ∈ maximalIdeal O

def finite_place_approximation_property : Prop := holds_for_all_frame_extensions fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (n' : ℕ) (C : integral_data F K n') (l : FinitePlace F)
  (O : ValuationSubring F) [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ ch (s : ℝ), O ≠ ⊤ → d ≠ 0 →
  2 ≤ genus_2 dual_algebraic_closure_Q K → (∀ a, a ∈ O ↔ l a ≤ 1) → (∀ y, C.is_fixed F y ↔ y ∈ Set.range (algebraMap K₀ K)) →
  approximation_condition_scheme_theoretic_main O d B θ ch s → ∃ (ν : ℕ) (m : ℕ → ℕ), ν ≤ dim (genus_2 dual_algebraic_closure_Q K) 2 ∧ (∀ i, 0 < m i) ∧
    ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧ good_generators_with_m_condition C X (genus_2 dual_algebraic_closure_Q K) l ν m

def bounded_symbol_existence_property : Prop := diophantine_approximation_main_3.frame_invariant_predicate fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : integral_data F K n) (X : Frame dual_algebraic_closure_Q K)
  (l : FinitePlace F) (s : ℝ), 2 ≤ genus_2 dual_algebraic_closure_Q K → (∀ y, P.is_fixed F y ↔ y ∈ Set.range j) → P.is_fixed F X.x →
    scheme_height_bound_property C (l.maximalIdeal.valuation F).valuationSubring s → ∃ (ν : ℕ) (m : ℕ → ℕ),
      ν ≤ dim (genus_2 dual_algebraic_closure_Q K) 2 ∧ (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧
        good_generators_with_m_condition P X (genus_2 dual_algebraic_closure_Q K) l ν m

end bounded_height_framework.scheme_height_bounds.Scheme
