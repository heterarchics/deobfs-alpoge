module
public import Proofs.number_field_p_adic

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds
open bounded_height_framework.V.number_field_p_adic_transfer NumberField Module diophantine_approximation_height_bounds
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

def place_product_formula : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0

def log_height_bounds_3 : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ x : F, ht x⁻¹ = ht x) ∧
  ∀ x : F, x ≠ 0 → ∀ v : InfinitePlace F, |Real.log (v x)| ≤ finrank ℚ F * ht x

def abs_norm_bounds : Prop := ∀ (F φ : Type) [Field F] [NumberField F] [Finite φ] (I : Ideal (𝓞 F)) (x : φ → 𝓞 F),
  (∀ f, x f ∈ I ∧ x f ≠ 0) → ∀ b : FinitePlace F → φ,
    Real.log (Ideal.absNorm I) ≤ -∑ᶠ w : FinitePlace F, Real.log (w (x (b w) : F))

def prime_part_ideals : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)) (u : 𝓞 F), u ∈ I → u ≠ 0 →
  ∀ S : Set (FinitePlace F), (∀ w ∈ S, ∃ x ∈ I, w (x : F) = 1) →
    -∑ᶠ (w : FinitePlace F) (_ : w ∈ S), Real.log (w (u : F)) ≤
      negation_vector (Algebra.norm ℤ u) - Real.log (Ideal.absNorm I)

def ideal_existence_with_height_bound : Prop := ∀ (F ζ : Type) [Field F] [NumberField F] [Fintype ζ] (z : ζ → F),
  ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧ (∀ x ∈ I, ∀ i, ∃ y : 𝓞 F, (y : F) = x * z i) ∧
    Real.log (Ideal.absNorm I) ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) ∧
    ∀ w : FinitePlace F, (∀ i, w (z i) ≤ 1) → ∃ x ∈ I, w (x : F) = 1

def approximation_with_infinite_place_control : Prop := ∀ (d : ℕ) (ζ : Type) [Fintype ζ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (z : ζ → F) (H : ℝ), 0 ≤ H → (∀ i, ht (z i) ≤ H) → ∀ t : InfinitePlace F → ℝ,
    K * H ≤ ∑ v, v.mult * t v → ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧
      ∀ v : InfinitePlace F, |Real.log (v (n : F)) - t v| ≤ 2 * d * discr_log_bound_height_bound_monomial_system F

def coprime_ideal_element_existence : Prop := ∀ (d : ℕ) (ζ : Type) [Fintype ζ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (z : ζ → F) (H : ℝ), discr_log_bound_height_bound_monomial_system F ≤ H → (∀ i, ht (z i) ≤ H) →
    ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧ log_house n ≤ K * H ∧
      -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z i) ≤ 1), Real.log (w (n : F)) ≤ K * discr_log_bound_height_bound_monomial_system F

def module_quotient_bound : Prop := ∀ (d : ℕ) (φ : Type) [Fintype φ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (L₀ : 𝓞 F) (L : φ → 𝓞 F) (H : ℝ), L₀ ≠ 0 → discr_log_bound_height_bound_monomial_system F ≤ H → log_house L₀ ≤ H →
    ∃ U M x : 𝓞 F, U ≠ 0 ∧ M ≠ 0 ∧ log_house U ≤ K * H ∧ log_house M ≤ K * discr_log_bound_height_bound_monomial_system F ∧
      x ∈ Ideal.span (insert L₀ (Set.range L)) ∧ M * L₀ = U * x ∧
      negation_vector (Algebra.norm ℤ L₀) - Real.log (Ideal.absNorm (Ideal.span (insert L₀ (Set.range L)))) ≤
        negation_vector (Algebra.norm ℤ U) + K * discr_log_bound_height_bound_monomial_system F

def bounded_span_representation_ideal_norm_height_bounds : Prop := ∀ (d : ℕ) (φ : Type) [Fintype φ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (L₀ : 𝓞 F) (L : φ → 𝓞 F) (x : 𝓞 F) (H : ℝ), L₀ ≠ 0 → discr_log_bound_height_bound_monomial_system F ≤ H → log_house L₀ ≤ H →
    (∀ f, log_house (L f) ≤ H) → log_house x ≤ H → x ∈ Ideal.span (insert L₀ (Set.range L)) →
    ∃ (g : φ → 𝓞 F) (μ : 𝓞 F), x = ∑ f, g f * L f + μ * L₀ ∧ (∀ f, log_house (g f) ≤ K * H) ∧ log_house μ ≤ K * H

def auxiliary_sum_nonvanishing_bound : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J T : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ), discr_log_bound_height_bound_monomial_system F ≤ J → (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) → 0 ≤ T → T ≤ C * J →
    ∃ (n : φ → 𝓞 F) (w : φ → ζ → 𝓞 F) (y : φ → 𝓞 F) (ν ν' : ℝ),
      (∀ f, n f ≠ 0 ∧ log_house (n f) ≤ ν ∧ ∀ i, (w f i : F) = n f * z f i ∧ log_house (w f i) ≤ ν) ∧
      (∀ f, log_house (y f) ≤ ν') ∧ T ≤ ν ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ ∑ f, (y f : F) * n f ^ A / β f ≠ 0 ∧
      d * (ν' + A * ν) ≤
        ∑ v : InfinitePlace F, v.mult * (Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) + Real.log (v (β (a v)))) +
          N * discr_log_bound_height_bound_monomial_system F

def fractional_ideal_norm_bounds : Prop := common_denominator_bound_number_field_p_adic_transfer → ideal_existence_with_height_bound
def height_sum_bound_2 : Prop := approximate_element_in_ideal → ideal_existence_with_height_bound → approximation_with_infinite_place_control
def place_multiplicity_sums : Prop := height_function_axioms_number_field_p_adic_transfer_2 → approximate_element_in_ideal → ideal_existence_with_height_bound → prime_part_ideals → coprime_ideal_element_existence
def quotient_bound_implication : Prop := height_function_axioms_number_field_p_adic_transfer_2 → approximate_element_in_ideal → module_quotient_bound
def span_reduction_implication : Prop := height_function_axioms_number_field_p_adic_transfer_2 → bounded_remainder_mod_integer → bounded_span_representation_ideal_norm_height_bounds
def height_valuation_estimates : Prop := height_function_axioms_number_field_p_adic_transfer_2 → approximate_element_in_ideal → log_height_bounds_3 → approximation_with_infinite_place_control → auxiliary_sum_nonvanishing_bound
def height_inequalities : Prop := height_function_axioms_number_field_p_adic_transfer_2 → common_denominator_bound_number_field_p_adic_transfer → log_height_bounds_3 → place_product_formula → abs_norm_bounds →
  coprime_ideal_element_existence → module_quotient_bound → bounded_span_representation_ideal_norm_height_bounds → auxiliary_sum_nonvanishing_bound → ideal_norm_height_bounds

theorem main_theorem_ideal_norm_height_bounds (product : place_product_formula) (absNorm : abs_norm_bounds) (integral_closure_submodule_valuation_subring_integral_closure_2 : prime_part_ideals)
    (filtration_shift_parameters : log_height_bounds_3) (ideal : fractional_ideal_norm_bounds) (sized : height_sum_bound_2)
    (coprime : place_multiplicity_sums) (quotient : quotient_bound_implication) (reduce : span_reduction_implication)
    (infinite : height_valuation_estimates) (parts : height_inequalities) : implication_to_uniform_parametrized_bound := fun f_is_additive theorem_b_approximate_element_in_ideal residue denominator =>
  parts f_is_additive denominator filtration_shift_parameters product absNorm (coprime f_is_additive theorem_b_approximate_element_in_ideal (ideal denominator) integral_closure_submodule_valuation_subring_integral_closure_2)
    (quotient f_is_additive theorem_b_approximate_element_in_ideal) (reduce f_is_additive residue)
    (infinite f_is_additive theorem_b_approximate_element_in_ideal filtration_shift_parameters (sized theorem_b_approximate_element_in_ideal (ideal denominator)))

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds
