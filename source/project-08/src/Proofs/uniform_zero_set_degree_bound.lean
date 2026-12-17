module
public import Proofs.conditional_implication_props

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main.constructible_set_conclusion_bundle
open NumberField Module Polynomial diophantine_approximation_height_bounds valuation_height_bounds_4.heights_valuations_kahler

def uniform_bounded_zero_set_bound : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (G : k[X][X]) (t y : K), transcendental_extension_with_trivial_residues_heights_valuations_kahler k K → entropy_axioms_full G t y → bounded_bivariate_polynomial G n →
    (upper_range_set k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (upper_range_set k K).encard + c) ∧ complexity_degree k K ≤ c

def singleton_degree_bound_implication : Prop := uniform_bounded_zero_set_bound → number_field_height_lemmas_height_bound_conjecture_chain_3 → ∀ n, existence_of_special_polynomials n →
  (∀ d, good_state_structure {d} fun C L => C * (1 + L)) → (∀ d, height_reduction_property n {d} fun C L => C * (1 + L)) → bounded_small_valuation_count

def universal_degree_bound_implication : Prop := uniform_bounded_zero_set_bound → ∀ n, existence_of_special_polynomials n →
  (good_state_structure Set.univ fun C L => C * (1 + L)) → (height_reduction_property n Set.univ fun C L => C * (1 + L)) → height_bound_for_good_polynomials

def singleton_linear_degree_bound_implication : Prop := uniform_bounded_zero_set_bound → number_field_height_lemmas_height_bound_conjecture_chain_3 → ∀ n, existence_of_special_polynomials n →
  (∀ d, good_state_structure {d} fun C L => L + C) → (∀ d, height_reduction_property n {d} fun C L => L + C) → bounded_valuation_count_by_degree

def uniform_bound_implies_height_bound_conjecture_chain_3 : Prop := uniform_bounded_zero_set_bound → bounded_valuation_count_by_degree → bounded_rational_points_on_curves

end bounded_height_framework.valuation_transcendence_main.constructible_set_conclusion_bundle
