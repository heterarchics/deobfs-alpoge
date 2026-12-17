import Proofs.witt_vector_valuation_filtration
import Proofs.witt_vector_height_bounds_2
import Proofs.poly_eval_variable_split
import Proofs.height_bound_generator_system
import Proofs.specialization_height_data
import Proofs.denominator_clearing_bound
import Proofs.number_field_approximation

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open MvPolynomial NumberField Module Height bounded_height_framework.V height_bound_monomial_system
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)
open bounded_height_framework.V.height_bound_assembly (combinatorial_data_structure ideal_witt_vector_condition)
open bounded_height_framework.V.height_bound_algebraic_independence (pair_nonvanishing_indexed_family loc_scale satisfies_ideal_with_nonvanishing no_algebraic_independence_from_ideal ideal_ker_condition)

def height_bound_function_number_field_height_approximation (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (1 + Real.log (finrank ℚ F)) ^ B + normalized_log_discriminant_algebraic_number_theory_minkowski F

def auxiliary_element_existence : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ)
    (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ log_house u ≤
      3 * (∑ᶠ w, n w) / finrank ℚ F + 2 * height_offset F ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A

def infinite_place_element_existence : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : InfinitePlace F → ℝ),
    (∀ w, 0 ≤ n w) →
  ∃ u : F, ht u ≤ (∑ w : InfinitePlace F, w.mult * n w) / finrank ℚ F + 4 * height_offset F ∧
    ∀ w : InfinitePlace F, n w + 1 ≤ -Real.log (w u) ∧ -Real.log (w u) ≤ n w + 3

def matrix_word_data : Prop := ∀ (X : transcendence_data_diophantine_approximation_framework_2), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, wronskian_determinant_diophantine_approximation_framework_2_3 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ,
        ∃ e : ℕ,
      ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ,
          ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 X.K F) (J : ℝ),
        (∀ g ∈ G, g ∈ z.A) → height_bound_function_number_field_height_approximation B' F ≤ ρ * J → (∀ y ∈ S, ht (z.val y) ≤ ρ * J) →
        (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * finrank ℚ F * J ≤ height_sum_diophantine_approximation_framework_2_3 (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_3 X.D (ξ β)))
            (fun β i => z.val (ξ β i)) a b →
        height_bound_exists_diophantine_approximation_framework_2 e (c * J) fun i => z.val (X.T i)

section Descent
variable {P : diophantine_approximation_height_bounds.Pair} (𝒰 : pair_nonvanishing_indexed_family P)
end Descent

def height_bound_monotonicity_number_field_height_approximation : Prop := ∀ (F : Type) [Field F] [NumberField F], height_bound_function_number_field_height_approximation 1 F = height_offset F ∧
  ∀ B : ℕ, 1 ≤ height_bound_function_number_field_height_approximation B F ∧ height_error_bound B F = B * height_bound_function_number_field_height_approximation B F ∧ ∀ B', B ≤ B' → height_bound_function_number_field_height_approximation B F ≤
      height_bound_function_number_field_height_approximation B' F
def approximation_constant_bounds : Prop := number_field_mixed_embedding_approximation → auxiliary_element_existence
def infinite_place_implication : Prop := number_field_ideal_element_bound → infinite_place_element_existence

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.height_bound_implications.shift_invariance_bounds height_bound_monomial_system
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.V.number_field_p_adic_transfer (specialize submodule_approximation_condition_number_field_p_adic_transfer_3 decomposition_data_divisor_weight_renamings homogeneous_polynomial_vanishing_number_field_p_adic_transfer)

structure solution_structure_number_field_height_approximation {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k B : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : 𝓞 F) :
    Prop where
  lift_scale_factor : height_bound_function_number_field_height_approximation B F ≤ ρ * J
  small : ∀ g, log_house (c g) ≤ ρ * J
  size : ∀ l, log_house (z l) ≤ τ l * J ∧ τ l ≤ k
  positive_det_nonzero_entry : eval_split_vars_hom c (z ∘ .inl) den ≠ 0
  rel : ∀ l, eval_split_vars_hom c (z ∘ .inl) den * z (.inr l) = eval_split_vars_hom c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ normalized_norm M ≤ k * J

def birational_geometry_bundle_main_estimates_and_descent : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ),
      ∃ ρ > (0 : ℝ), ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    solution_structure_number_field_height_approximation den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * normalized_norm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_over_Zp p), k < p → IsUnit (s M) →
      denominator_power_element p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      submodule_approximation_condition_number_field_p_adic_transfer_3 p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ (r * J) fun i => z (.inl (e i))

def inverse_approximation_element : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : 𝓞 F) (X : ℝ), g ≠ 0 →
    2 * height_offset F ≤ X →
  ∃ a : 𝓞 F, log_house a ≤ X + 1 ∧ X - 1 ≤ normalized_norm (1 + a * g)

def trace_denominator_existence : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ δ : 𝓞 F, δ ≠ 0 ∧ log_house δ ≤
    3 * height_offset F ∧
  ∀ x : F, (∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) → ∃ x' : 𝓞 F, (x' : F) = δ * x

abbrev variable_index_type_number_field_p_adic_transfer (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 3 ⊕ μ ⊕ μ × μ × Bool

def denominator_constraints {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (variable_index_type_number_field_p_adic_transfer α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl _) => X (.inr (.inl 1)) - (1 + X (.inr (.inl 0)) * rename (.inl ∘ .inl) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 2)) * X (.inr (.inr (.inr (b, i, false)))))

def variable_selection_map {α β μ : Type} (u : α) : ℕ → variable_index_type_number_field_p_adic_transfer α β μ
  | 0 => .inr (.inl 1)
  | 1 => .inl (.inl u)
  | _ => .inr (.inl 2)

def coefficient_sequence (a G : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a
  | _ => G

def denominator_clearing_with_place_control : Prop := ∀ (F : Type) [Field F] [NumberField F] (ζ : Type) [Fintype ζ] (z : ζ → F)
    (ν : ℝ),
  ∑ i, ht (z i) + 2 * height_offset F ≤ ν → ∃ (n : Bool → 𝓞 F) (w : Bool → ζ → 𝓞 F),
    (∀ s, n s ≠ 0 ∧ log_house (n s) ≤ ν ∧ ∀ i, (w s i : F) = n s * z i ∧ log_house (w s i) ≤ ν) ∧
    (∀ v : InfinitePlace F, (∀ i, v (z i) ≤ 1) → ν - 2 ≤ Real.log (v (n true : F))) ∧
    ∀ S : Finset (FinitePlace F), (∀ v ∈ S, ∀ i, v (z i) ≤ 1) →
      ∑ v ∈ S, -Real.log (v (n false : F)) ≤ finrank ℚ F * (2 * height_offset F)

def existence_of_bounded_coefficients_number_field_height_approximation : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ y : φ → 𝓞 F, (∀ f, log_house (y f) ≤ (Fintype.card φ + 2) * height_offset F) ∧
    ∀ (v : InfinitePlace F) f, v (x f) ≤ v (∑ f', y f' * x f')

def linear_combination_denominator : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ (g : φ → 𝓞 F) (U M μ : 𝓞 F), U ≠ 0 ∧ M ≠ 0 ∧ log_house M ≤ 4 * height_offset F ∧
    (∀ a ∈ U :: μ :: (Finset.univ.toList.map g), log_house a ≤ ∑ f,
        ht (x f) + (Fintype.card φ + 5) * height_offset F) ∧
    (M : F) = U * (∑ f, g f * x f + μ) ∧ ∀ (w : FinitePlace F) f, w (U * x f) ≤ 1

def ideal_norm_height_bounds : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), height_offset F ≤ J →
        (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ log_house (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ log_house (w f s i) ≤ ν) ∧
      (∀ f, log_house (y f) ≤ ν' ∧ log_house (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ log_house U ≤
          N * J ∧ M ≠ 0 ∧
      log_house M ≤ N * height_offset F ∧ log_house μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + log_absolute_value_diophantine_approximation_framework_2 β a b / finrank ℚ F ≤ normalized_norm U + N * height_offset F

def mixed_embedding_approximation : Prop := number_field_mixed_embedding_approximation → inverse_approximation_element
def different_ideal_discriminant : Prop := number_field_ideal_element_bound → trace_denominator_existence
def implication_to_scaling_bound : Prop := number_field_ideal_element_bound → denominator_clearing_with_place_control
def implication_to_bounded_coefficients : Prop := number_field_mixed_embedding_approximation → existence_of_bounded_coefficients_number_field_height_approximation
def number_field_height_bounds_3 : Prop := number_field_mixed_embedding_approximation → number_field_ideal_element_bound → linear_combination_denominator

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller

end
