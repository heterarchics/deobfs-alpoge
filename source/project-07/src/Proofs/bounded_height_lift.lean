module
public import Proofs.schwarz_lemma_heights
public import Proofs.derivative_height_vanishing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

def height_and_iterate_bounds (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : witt_polynomial_data F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K),
    basis_structure 𝓑 P₀ y g H → (∀ j, witt_vector_construction 𝓑 y H (q j)) → separating_valuations_heights_valuations_kahler 𝓑 q →
      ∃ S : Finset F, S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
        ∀ w : AbsoluteValue F ℝ, IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) →
          (∀ j b (k : ℕ), w (valuation_apply_x (q j) (𝓑.D^[k] (𝓑.s b))) ≤ 1) ∧ (∀ j, w (valuation_apply_x (q j) 𝓑.t) ≤ 1) ∧
          (∀ j, ∀ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, w (((e : ℕ) : F) - valuation_apply_x (q j) 𝓑.t)⁻¹ ≤ 1) ∧
          w ((Matrix.of fun j b => valuation_apply_x (q j) (𝓑.s b)).det)⁻¹ ≤ 1

def coefficient_integrality_property_heights_valuations_kahler_3 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : witt_polynomial_data F K) (y : K) (H : ℝ) (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty))
  (z : valuation_data_diophantine_approximation_framework_2 P.L F) (w : AbsoluteValue F ℝ) (L : ℕ), (∀ j, witt_vector_construction 𝓑 y H (q j)) → separating_valuations_heights_valuations_kahler 𝓑 q →
    derivation_valuation_ring P z (Sum.elim q Empty.elim) → IsNonarchimedean w → w (L.factorial : F) = 1 →
    (∀ j b (k : ℕ), w (valuation_apply_x (q j) (𝓑.D^[k] (𝓑.s b))) ≤ 1) → (∀ j, w (valuation_apply_x (q j) 𝓑.t) ≤ 1) →
    (∀ j, ∀ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, w (((e : ℕ) : F) - valuation_apply_x (q j) 𝓑.t)⁻¹ ≤ 1) →
    w ((Matrix.of fun j b => valuation_apply_x (q j) (𝓑.s b)).det)⁻¹ ≤ 1 →
      ∀ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, ∀ (D : ℕ) β, 4 * D ≤ L →
        w ((one_point_to_dual z (normalized_derivation_polynomial P e D)).coeff β) ≤ 1

def lift_implies_bounded_height : Prop :=
  ultrafilter_limit_field_axioms → basis_coefficient_vanishing → ∀ G G' : ℕ → ℕ, Lift G G' → main_theorem_statement_heights_valuations_kahler G → height_and_iterate_bounds G'

def main_implication_chain_heights_valuations_kahler_4 : Prop :=
  main_hypothesis_implies_vanishing → lift_implies_bounded_height → coefficient_integrality_property_heights_valuations_kahler_3 → lift_preserves_property_heights_valuations_kahler

end valuation_height_bounds_4.heights_valuations_kahler
