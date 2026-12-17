module
public import Proofs.schwarz_lemma_heights
public import Proofs.transcendental_height_valuations

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

def iterated_derivation_bound_heights_valuations_kahler (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y f : K) (D : Derivation F K K) (g : ℕ) (H : ℝ), entropy_axioms_full P t y → D t = 1 → bounded_bivariate_polynomial P g →
    bounded_level_bound P ≤ H → homogeneous_eval_membership_relation F t y g H f → ∀ m : ℕ,
      homogeneous_eval_membership_relation F t y (G g * (m + 1)) (G g * (m + 1) * (1 + H + Real.log (m + 1))) (D^[m] f)

def main_conjecture_with_growth : Prop := height_pred_closed_under_inverse → iterated_derivation_bound_heights_valuations_kahler fun g => gen_bound_four_g_plus_one_pow_four^[4] (g + 1)

def implication_prop_a_heights_valuations_kahler : Prop := main_conjecture_with_growth → main_implication_chain_heights_valuations_kahler_2

def implication_prop_b_heights_valuations_kahler : Prop := height_pred_closed_under_inverse → main_conjecture_with_growth →
  nonvanishing_empty_implication_heights_valuations_kahler_2 → main_implication_chain_heights_valuations_kahler_2

end valuation_height_bounds_4.heights_valuations_kahler
