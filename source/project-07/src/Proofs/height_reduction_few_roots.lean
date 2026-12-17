module
public import Proofs.kahler_differential_rank

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main.height_bound_implication_chain
open NumberField Module Polynomial IntermediateField diophantine_approximation_height_bounds valuation_height_bounds_4.heights_valuations_kahler

def bounded_zero_set_count : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K), entropy_axioms_full G t y → bounded_bivariate_polynomial G n →
    (upper_range_set k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (upper_range_set k K).encard + c) ∧ kaehler_differential_rank k K ≤ c

def existence_of_special_polynomials (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], transcendental_extension_with_trivial_residues_heights_valuations_kahler k K →
  2 ≤ kaehler_differential_rank k K → ∃ (G : k[X][X]) (t y : K), entropy_axioms_full G t y ∧ bounded_bivariate_polynomial G (n (kaehler_differential_rank k K))

def good_state_structure (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ n, ∃ (N : ℕ) (C₁ : ℝ), ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K] (G : F₀[X][X])
    (t y : K), finrank ℚ F₀ = d → transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → 2 ≤ kaehler_differential_rank F K → entropy_axioms_full (G.map (mapRingHom (algebraMap F₀ F))) t y →
    bounded_bivariate_polynomial G n → (Prod.fst '' {p : F₀ × F₀ | G.evalEval p.1 p.2 = 0 ∧
      C₁ * (1 + max_coeff_nat_abs G + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) < ht p.1 + ht p.2}).encard ≤ N

def height_reduction_property (n : ℕ → ℕ) (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ g, 2 ≤ g → ∃ C₁ : ℝ, ∀ η > (0 : ℝ), ∃ N : ℕ,
  ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K]
    (G : F₀[X][X]) (t y : K) (T : Set (F₀ × F₀)) (H : ℝ), finrank ℚ F₀ = d → transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → kaehler_differential_rank F K = g →
    entropy_axioms_full (G.map (mapRingHom (algebraMap F₀ F))) t y → bounded_bivariate_polynomial G (n g) → max_coeff_nat_abs G ≤ H →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0 ∧ ht p.1 + ht p.2 ≤ H) → N < (Prod.fst '' T).encard →
      (∃ (G' : F₀[X][X]) (t' y' : K), entropy_axioms_full (G'.map (mapRingHom (algebraMap F₀ F))) t' y' ∧ bounded_bivariate_polynomial G' (n g) ∧
        max_coeff_nat_abs G' ≤ η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C) ∧
      ∃ p ∈ T, ht p.1 + ht p.2 ≤ C₁ * max_coeff_nat_abs G + η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C

def number_field_height_lemmas_height_bound_conjecture_chain_3 : Prop :=
  (∀ d, ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ), finrank ℚ F ≤ d → adjoin ℚ T = ⊤ →
    0 ≤ H → (∀ x ∈ T, ht x ≤ H) → Real.log |(discr F : ℝ)| ≤ c * (1 + H)) ∧
  (∀ (d : ℕ) (H : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B) ∧
  ∀ (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀), ht (f x) = ht x

def implies_bounded_height_few_roots : Prop := ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → bounded_height_framework.V.height_upper_bound_property_diophantine_approximation_framework_2 𝒟 err → good_state_structure 𝒟 err

def implies_height_reduction_height_bound_conjecture_chain_3 (n : ℕ → ℕ) : Prop :=
  ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → bounded_height_framework.V.height_upper_bound_property_diophantine_approximation_framework_2 𝒟 err → height_reduction_property n 𝒟 err

def conditional_main_theorem_singleton_case : Prop := bounded_zero_set_count → number_field_height_lemmas_height_bound_conjecture_chain_3 → ∀ n, existence_of_special_polynomials n →
  (∀ d, good_state_structure {d} fun C L => C * (1 + L)) → (∀ d, height_reduction_property n {d} fun C L => C * (1 + L)) → bounded_small_valuation_count

def univ_case_implication : Prop := bounded_zero_set_count → ∀ n, existence_of_special_polynomials n →
  (good_state_structure Set.univ fun C L => C * (1 + L)) → (height_reduction_property n Set.univ fun C L => C * (1 + L)) → height_bound_for_good_polynomials

def facts_to_conclusion : Prop := number_field_height_lemmas_height_bound_conjecture_chain_3 → height_bound_for_good_polynomials → many_isomorphic_extensions

def singleton_case_implication : Prop := bounded_zero_set_count → number_field_height_lemmas_height_bound_conjecture_chain_3 → ∀ n, existence_of_special_polynomials n →
  (∀ d, good_state_structure {d} fun C L => L + C) → (∀ d, height_reduction_property n {d} fun C L => L + C) → bounded_valuation_count_by_degree

def main_conjecture_chain_two_height_bound_conjecture_chain_3 : Prop := bounded_zero_set_count → bounded_valuation_count_by_degree → bounded_rational_points_on_curves

end bounded_height_framework.valuation_transcendence_main.height_bound_implication_chain
