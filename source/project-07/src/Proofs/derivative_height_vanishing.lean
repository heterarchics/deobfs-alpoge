module
public import Proofs.growth_bound_lift

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

def basis_coefficient_vanishing : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : witt_polynomial_data F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : upper_range_set F K),
    basis_structure 𝓑 P₀ y g H → witt_vector_construction 𝓑 y H O → ∀ v : Fin (𝓑.m + 1) → F,
      (∀ l l', v l * valuation_apply_x O (𝓑.ω l') + valuation_apply_x O (𝓑.ω l) * v l' =
        ∑ a, (𝓑.table l l' a).eval (valuation_apply_x O 𝓑.t) * v a) → v = 0

def iterated_derivative_height_bound_heights_valuations_kahler (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : witt_polynomial_data F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : upper_range_set F K),
    basis_structure 𝓑 P₀ y g H → witt_vector_construction 𝓑 y H O → ∀ l (k : ℕ),
      ht (valuation_apply_x O (𝓑.D^[k] (𝓑.ω l)) / k.factorial) ≤ G (g + k) * (1 + H)

def foldr_membership_height_bound (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : witt_polynomial_data F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ)
  (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) (z : valuation_data_diophantine_approximation_framework_2 P.L F),
    basis_structure 𝓑 P₀ y g H → (∀ j, witt_vector_construction 𝓑 y H (q j)) → separating_valuations_heights_valuations_kahler 𝓑 q →
    derivation_valuation_ring P z (Sum.elim q Empty.elim) → ∀ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, ∀ w : List 𝓑.witt_polynomial_data_index_type,
      w.foldr (fun a f => derived_automorphism P a f) (characteristic_polynomial_value P e / characteristic_polynomial_value P 0) ∈ z.A ∧
        ht (z.val (w.foldr (fun a f => derived_automorphism P a f) (characteristic_polynomial_value P e / characteristic_polynomial_value P 0))) ≤
          G (g + w.length) * (1 + H)

def polynomial_coefficient_height_and_support_bound (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : witt_polynomial_data F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ)
  (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)) (z : valuation_data_diophantine_approximation_framework_2 P.L F),
    basis_structure 𝓑 P₀ y g H → (∀ j, witt_vector_construction 𝓑 y H (q j)) → separating_valuations_heights_valuations_kahler 𝓑 q →
    derivation_valuation_ring P z (Sum.elim q Empty.elim) → ∀ e ≤ Fintype.card 𝓑.witt_polynomial_data_index_type, ∀ m : ℕ,
      (∀ β, (partial_derivative_coeff_test_matrix_bilinear_expansion P (characteristic_polynomial_value P e / characteristic_polynomial_value P 0) m).coeff β ∈ z.A ∧
        ht (z.val ((partial_derivative_coeff_test_matrix_bilinear_expansion P (characteristic_polynomial_value P e / characteristic_polynomial_value P 0) m).coeff β)) ≤ G (g + m) * (1 + H)) ∧
      (partial_derivative_coeff_test_matrix_bilinear_expansion P (characteristic_polynomial_value P e / characteristic_polynomial_value P 0) m).support.card ≤ (m + 1) ^ g

def main_hypothesis_implies_vanishing : Prop := ultrafilter_limit_field_axioms → basis_coefficient_vanishing

def main_implies_iterated_derivative_bound : Prop :=
  ultrafilter_limit_field_axioms → basis_coefficient_vanishing → ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → iterated_derivative_height_bound_heights_valuations_kahler (G^[3])

def main_implies_triple_iterate_height_bound : Prop :=
  ultrafilter_limit_field_axioms → ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → iterated_derivative_height_bound_heights_valuations_kahler G → growth_bound_condition_heights_valuations_kahler (G^[3])

def main_implies_triple_iterate_foldr_bound : Prop :=
  ultrafilter_limit_field_axioms → ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → growth_bound_condition_heights_valuations_kahler G → foldr_membership_height_bound (G^[3])

def foldr_to_polynomial_bound : Prop :=
  ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → foldr_membership_height_bound G → polynomial_coefficient_height_and_support_bound (G^[3])

def main_implies_triple_iterate_polynomial_bound : Prop :=
  ultrafilter_limit_field_axioms → ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → polynomial_coefficient_height_and_support_bound G → coefficient_height_bound_heights_valuations_kahler (G^[3])

def first_chain_conclusion : Prop :=
  main_hypothesis_implies_vanishing → main_implies_iterated_derivative_bound → main_implies_triple_iterate_height_bound → lift_preserves_growth_bound_heights_valuations_kahler

def second_chain_conclusion : Prop :=
  main_implies_triple_iterate_foldr_bound → foldr_to_polynomial_bound → main_implies_triple_iterate_polynomial_bound → lift_preserves_strong_bound

end valuation_height_bounds_4.heights_valuations_kahler
