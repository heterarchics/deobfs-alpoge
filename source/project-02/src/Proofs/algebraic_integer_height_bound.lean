import Proofs.subalgebra_extension_existence
import Proofs.bounded_coefficient_height

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_chart_data
open integral_covering_and_lifting (leading_term_at_k bounded_support_step)
open integral_covering_and_lifting.coefficient_bundle (pair_with_step_bound)
open differential_operator_structure (order_gap_property coprime_polynomial_existence valuation_coefficients valuation_hahn_evaluation evaluation_uniqueness_small_ball local_existence_statement valuation_transfer_main)

def inverse_integral_element_integral : Prop := ∀ (E : Type) [Field E] (S : Subring E) (k : ℕ) (u : E⸨X⸩), leading_term_at_k k u → bounded_support_step S u →
  bounded_support_step S u⁻¹

def nonarchimedean_log_bound : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), approximation_property_height_bound_conjectures_3 g χ v ι μ →
  bounded_coefficient_condition_height_bound_conjectures_3 m χ η → local_chart_compatibility g v ι μ ∧ ∃ (y : E⸨X⸩) (a : Fin n → E) (N : ℕ), leading_term_at_k (2 * g) y ∧
    bounded_support_step {b | v b ≤ 1} y ∧ (∀ i, v (a i) ≤ 1) ∧ ∀ Ψ : F⸨X⸩ →+* E⸨X⸩, (∀ b : A, Ψ b.1 = ι b) →
      (∏ i, (y - algebraMap E _ (a i))) ^ N * Ψ η ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
        (Set.range fun b : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (b i).1))

def finite_place_bound_coefficient : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (g n m : ℕ)
  (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue F ℝ) (w : FinitePlace E) (ι : A →ₐ[F] E⸨X⸩) (μ : E)
  (η : F⸨X⸩), 0 < g → 0 < m → order_gap_property g A → (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → approximation_property_height_bound_conjectures_3 g χ w.1 ι μ →
    bounded_coefficient_condition_height_bound_conjectures_3 m χ η → integer_valued_on_kernel m A η v → w (μ ^ m * algebraMap F E (η.coeff 0)) ≤ 1

def infinite_place_norm_bound_hahn_series_main_theorems : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g → 0 < m → order_gap_property g A →
  approximation_property_height_bound_conjectures_3 g χ (InfinitePlace.mk σ).1 ι μ → bounded_coefficient_condition_height_bound_conjectures_3 m χ η → complex_integral_derivative_condition m A η (σ.comp (algebraMap F E)) →
    ‖σ (μ ^ m * algebraMap F E (η.coeff 0))‖ ≤ 50 ^ m

def extend_embeddings_degree_bound : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (g n : ℕ)
  (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F), order_gap_property g A → order_gap_property g (cast_succ_2 A E) ∧
    ∃ χ' : Fin n → cast_succ_2 A E →ₐ[E] E, compatible_algebra_homomorphisms χ χ' ∧
      ∀ h : ℝ, height_bound_property_height_bound_conjectures_3_3 g χ h → height_bound_property_height_bound_conjectures_3_3 g χ' (finrank F E * h)

def algebraic_integer_height_bound_hahn_series_main_theorems : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (h : ℝ), 0 < g → 0 < m → order_gap_property g A → height_bound_property_height_bound_conjectures_3_3 g χ h →
    height_bound_condition_height_bound_conjectures_3 m χ (m * (h + 4 * finrank ℚ F))

def strengthened_parameter_bound : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g → uniform_height_bound_statement_height_bound_conjectures_3_3 g n r ε B → main_quantitative_condition g n r ε (B + 4 * r)

def zero_dimension_reduction : Prop := ∀ (g r : ℕ) (ε B : ℝ), main_quantitative_condition g 0 r ε B → derivative_height_conjecture_statement g r ε B

def main_implication_chain_finite_place : Prop := coprime_polynomial_existence → valuation_coefficients → inverse_integral_element_integral → nonarchimedean_log_bound → finite_place_bound_coefficient

def main_implication_chain_infinite_place : Prop := coprime_polynomial_existence → valuation_hahn_evaluation → evaluation_uniqueness_small_ball → local_existence_statement → nonarchimedean_log_bound → infinite_place_norm_bound_hahn_series_main_theorems

def auxiliary_implication_algebraic : Prop := pair_with_step_bound → valuation_transfer_main → extend_embeddings_degree_bound

def height_bound_from_auxiliary_prop : Prop := valuation_transfer_main → finite_place_bound_coefficient → infinite_place_norm_bound_hahn_series_main_theorems → algebraic_integer_height_bound_hahn_series_main_theorems

def parameter_bound_from_height_prop : Prop := extend_embeddings_degree_bound → algebraic_integer_height_bound_hahn_series_main_theorems → strengthened_parameter_bound

structure valuation_subring_axioms : Prop where
  inverse_integral_elem : inverse_integral_element_integral
  clear : nonarchimedean_log_bound
  finite_place_implication : main_implication_chain_finite_place
  infinite_place_chain : main_implication_chain_infinite_place
  alg_implication : auxiliary_implication_algebraic
  height_bound_from_auxiliary_prop_2 : height_bound_from_auxiliary_prop
  param_bound_from_height : parameter_bound_from_height_prop
  h_zero_dim_reduction : zero_dimension_reduction

theorem valuation_subring_axioms.top (h : valuation_subring_axioms) (cells : pair_with_step_bound) (pull : coprime_polynomial_existence) (val_coefficients : valuation_coefficients) (convergent : valuation_hahn_evaluation)
    (evaluation_uniqueness : evaluation_uniqueness_small_ball) (local_existence_main : local_existence_statement) (nonempty_extension_existence_valuation_ideal_multiplicative_properties : valuation_transfer_main) : strengthened_parameter_bound ∧ zero_dimension_reduction := by
  have inverse_integral_elem : inverse_integral_element_integral := h.inverse_integral_elem
  have clear : nonarchimedean_log_bound := h.clear
  have finite_place_implication : finite_place_bound_coefficient := h.finite_place_implication pull val_coefficients inverse_integral_elem clear
  have infinite_place_chain : infinite_place_norm_bound_hahn_series_main_theorems := h.infinite_place_chain pull convergent evaluation_uniqueness local_existence_main clear
  have alg_implication : extend_embeddings_degree_bound := h.alg_implication cells nonempty_extension_existence_valuation_ideal_multiplicative_properties
  have height_bound_from_auxiliary_prop_2 : algebraic_integer_height_bound_hahn_series_main_theorems := h.height_bound_from_auxiliary_prop_2 nonempty_extension_existence_valuation_ideal_multiplicative_properties finite_place_implication infinite_place_chain
  have param_bound_from_height : strengthened_parameter_bound := h.param_bound_from_height alg_implication height_bound_from_auxiliary_prop_2
  have h_zero_dim_reduction : zero_dimension_reduction := h.h_zero_dim_reduction
  exact ⟨param_bound_from_height, h_zero_dim_reduction⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_chart_data
