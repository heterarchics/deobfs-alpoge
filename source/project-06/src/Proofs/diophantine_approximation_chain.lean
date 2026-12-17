import Proofs.prime_existence_height_approx

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.diophantine_approximation_main_6
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.height_bound_implications.shift_invariance_bounds height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
  bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.V.number_field_p_adic_transfer (submodule_approximation_condition_number_field_p_adic_transfer_2)

def matrix_invertibility_with_small_entries : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ],
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L → (∀ i, log_house (y i) ≤ Y) →
    L + Y + 20 * (Fintype.card μ + 1) * height_bound_constant_def F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, log_house (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      log_house (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + 20 * (Fintype.card μ + 1) * height_bound_constant_def F ∧
      log_house (t b) ≤ 2 * Real.log w ∧ log_house (v b i) ≤ 2 * Real.log w

def witt_coefficient_vanishing : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∀ G k' : ℕ,
  16 * (a + a' + κ + E + k + N + G + 4) ^ 3 ≤ k' →
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (witt_vector_over_Zp p)) (num : β → MvPolynomial α (witt_vector_over_Zp p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : variable_index_type_number_field_p_adic_transfer α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → submodule_approximation_condition_number_field_p_adic_transfer_2 p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) : ℕ) * t ≤ γ 0 → γ' ≤ γ 1 →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) : ℕ) * t + (a' + G) * s ≤ γ 2 → ∀ x : variable_index_type_number_field_p_adic_transfer α β μ → witt_vector_over_Zp p,
      Witt_vector_vanishing_condition p n 3 k' x (constraint_polynomial_system_number_field_p_adic_transfer den num e E mon) (variable_selection_map u) (coefficient_sequence a G) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def height_bound_coefficient_diophantine_approximation_main_5 (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ) : ℕ :=
  ⌈100 * (A + 2) * ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ^ 2 * (max C 0 + 1)⌉₊

def existence_of_numerator_denominator_decomposition : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ),
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), height_bound_constant_def F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ log_house (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ log_house (w f s i) ≤ ν) ∧
      (∀ f, log_house (y f) ≤ ν' ∧ log_house (g f) ≤ height_bound_coefficient_diophantine_approximation_main_5 ζ φ A C * J) ∧ ν ≤ height_bound_coefficient_diophantine_approximation_main_5 ζ φ A C * J ∧
      ν' ≤ height_bound_coefficient_diophantine_approximation_main_5 ζ φ A C * J ∧ U ≠ 0 ∧ log_house U ≤ height_bound_coefficient_diophantine_approximation_main_5 ζ φ A C * J ∧ M ≠ 0 ∧
      log_house M ≤ height_bound_coefficient_diophantine_approximation_main_5 ζ φ A C * height_bound_constant_def F ∧ log_house μ ≤ height_bound_coefficient_diophantine_approximation_main_5 ζ φ A C * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + logarithmic_height_sum_diophantine_approximation_framework_2 β a b / finrank ℚ F ≤ local_height_weight U + height_bound_coefficient_diophantine_approximation_main_5 ζ φ A C * height_bound_constant_def F

def euclidean_embedding_lattice : Prop := trace_integrality_multiplier → division_approximation_property_algebraic_number_theory_minkowski → matrix_invertibility_with_small_entries
def theorem_chain_two_diophantine_approximation_main_5 : Prop := combined_conclusion_height_bound_roth_theorem → witt_coefficient_vanishing
def height_place_bounds : Prop := scaling_bound_with_height_control → existence_of_bounded_coefficients_number_field_height_approximation → existence_of_auxiliary_elements → existence_of_numerator_denominator_decomposition

end bounded_height_framework.diophantine_approximation_bounds.diophantine_approximation_main_6
