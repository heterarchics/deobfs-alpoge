import Proofs.diophantine_tuple_repackage
import Proofs.valuation_composition_2

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties NumberField Module Height IntermediateField
open bounded_height_framework.schneider_transcendence_height (valuation_integrality_condition_schneider_transcendence_height dominates_or_invertible)

namespace bounded_height_framework.height_valuation_transfer

def height_bound_with_derivations_height_valuation_transfer : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m r β : ℕ) (τ : Fin p → K)
  (f : Fin (p + 1) → K) (t : Fin r → k) (D : Fin p → Derivation k K K) (u : Fin β → Fin p → K) (S : Finset k)
  (T₀ : Finset K), (⊤ : IntermediateField ℚ k).FG → IsTranscendenceBasis ℚ t → AlgebraicIndependent k τ → f 0 ≠ 0 →
  AlgebraicIndependent k (fun l : Fin p => f l.succ / f 0) → (∀ i, IsAlgebraic (adjoin k (Set.range τ)) (f i)) →
  (∀ a i, D a (τ i) = if a = i then 1 else 0) →
  (∀ b, schneider_transcendence_height.wit_jacobian_determinant D (u b) ≠ 0 ∧ ∀ i, u b i ∈ adjoin k (Set.range τ ∪ Set.range f)) →
  (∀ a ∈ T₀, IsAlgebraic (adjoin k (Set.range τ)) a) → ∃ G₀ : Finset K, T₀ ⊆ G₀ ∧
    (∀ a ∈ G₀, a ∈ T₀ ∨ a ∈ adjoin k (Set.range τ ∪ Set.range f)) ∧ ∀ (C₁ : ℝ) (d : ℕ), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom K F) (B : ℝ), finrank ℚ F = d → 0 ≤ B → (∀ a ∈ G₀, a ∈ z.A) →
      (∀ q : ℚ, (q : K) ∈ z.A) → (∃ a b, logHeight (fun i => z.val (f i)) ≤
        m * height_sum_diophantine_approximation_framework_2_2 (fun c => z.val (schneider_transcendence_height.wit_jacobian_determinant D (u c))) (fun c i => z.val (u c i)) a b +
          C₁ * (finrank ℚ F + ∑ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) + B)) → ∀ a ∈ G₀, logHeight₁ (z.val a) ≤
            C * (1 + Real.log |(discr F : ℝ)| + ∑ i, logHeight₁ (z.val (algebraMap k K (t i))) + B)

def height_bound_over_extension : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (Δ : delta_structure X)
  (p m : ℕ) (E : IntermediateField L K) (τ : Fin p → E) (f : Fin (p + 1) → E) (T₀ : Finset E), has_transcendence_basis L E p →
  Δ.delta_solution_property m (fun a => (τ a : K)) (fun i => (f i : K)) → ∃ (r : ℕ) (t : Fin r → L) (G : Finset K) (G₀ : Finset E),
    AlgebraicIndependent ℚ t ∧ T₀ ⊆ G₀ ∧ ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom K F)
      (T : Finset F), finrank ℚ F = d → valuation_integrality_condition_schneider_transcendence_height z G → (∀ a ∈ G₀, (a : K) ∈ z.A) → (∀ q : ℚ, (q : K) ∈ z.A) →
      (∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.repackage_diophantine_tuple.degree_preservation_with_transcendental z w) → ∀ a ∈ G₀, logHeight₁ (z.val (a : K)) ≤
        C * (1 + Real.log |(discr F : ℝ)| + ∑ i, logHeight₁ (z.val (algebraMap L K (t i))) + ∑ c ∈ T, logHeight₁ c)

def reduction_data_structure_linear_recurrence_and_polynomial_bounds : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (Δ : delta_structure X) (F N : Type)
  [Field F] [Algebra F L] [Field N] [NumberField N] (s : pointed_stalk_hom K F) (π : pointed_stalk_hom F N) (y : Fin (X.M + 1) → F)
  (T : Finset F) (w : FinitePlace N), specialization_compatibility_height_valuation_transfer X s.A s.φ y → valuation_ring_solution_bound Δ T y → dominates_or_invertible π →
  (∀ j l, aeval X.x (Δ.eqn j l) ∈ galois_descent_specialization_result X F) → (∀ c ∈ T, c ∈ π.A ∧ w (π.val c) ≤ 1) →
    Δ.repackage_diophantine_tuple.degree_preservation_with_transcendental (schneider_transcendence_height.transcendence_basis_valuation_composition.comp π s) w

end bounded_height_framework.height_valuation_transfer
