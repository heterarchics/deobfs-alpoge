import Proofs.normalized_height_bound

noncomputable section
namespace bounded_height_framework.valuation_dichotomy_main.Field
open NumberField IsDedekindDomain valuation_derivation_core

def finite_solution_set_conjecture : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (c : Fin 4 → F),
  S.Finite → {s : Fin 4 → F | good_four_tuple s ∧ ∃ (x : Fin 4 → F) (n : Fin 4 → ℕ), (∃ i, n i ≠ 8) ∧
    (∀ i, 7 ≤ n i ∧ s i = c i * x i ^ n i / (c 0 * x 0 ^ n 0)) ∧
    ∀ v ∉ S, (Finset.univ.sup fun i => v.valuation F (x i)) = 1}.Finite
def valuation_condition_finiteness : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (i : Fin 4),
  S.Finite → {s : Fin 4 → F | s 0 = 1 ∧ good_four_tuple s ∧ (eighth_power_decomposition fun j => algebraMap F (AlgebraicClosure F) (s j)) ∧
    ∀ v ∉ S, v.valuation F (s i) ≠ WithZero.exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j)}.Finite

def implies_valuation_finiteness : Prop := ∀ A, separable_polynomial_height_bound_field_height_bounds A → valuation_condition_finiteness
def implies_main_finiteness_field_height_bounds_2 : Prop := ∀ e C G G' A, bounded_model_framework e C G G' A → valuation_condition_finiteness → finite_solution_set_conjecture

end bounded_height_framework.valuation_dichotomy_main.Field
