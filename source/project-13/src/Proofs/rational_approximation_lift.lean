import Proofs.teichmuller_lift_construction
import Proofs.number_field_height_approx

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.height_bound_implications.shift_invariance_bounds height_bound_monomial_system
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)
open bounded_height_framework.V.number_field_p_adic_transfer (specialize submodule_approximation_condition_number_field_p_adic_transfer_3 decomposition_data_divisor_weight_renamings homogeneous_polynomial_vanishing_number_field_p_adic_transfer)
open bounded_height_framework.V.height_bound_assembly (combinatorial_data_structure ideal_witt_vector_condition)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent bounded_model_condition height_growth_bound_algebraic_independence_bounding)
open Fintype (card)

def auxiliary_prop_for_main_result {γ σ ν ζ φ : Type} (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
    (e B : ℕ) (δ C r ρ : ℝ) :
    Prop := ∀ (F : Type) [Field F] [NumberField F]
    (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    height_bound_function_number_field_height_approximation B F ≤ ρ * J → ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
    ht ϑ ≤ C * J → eval_split_vars_hom c t 𝒜.D ≠ 0 → poly_eval_via_split_hom c t ϑ 𝒜.W = 0 → (∀ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) ≠ 0) →
    (∀ (w : FinitePlace F) i, w (poly_eval_via_split_hom c t ϑ (𝒜.z (b w) i) / eval_split_vars_hom c t 𝒜.D) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (poly_eval_via_split_hom c t ϑ (𝒜.z (a v) i) / eval_split_vars_hom c t 𝒜.D) ≤ 1) →
    δ * finrank ℚ F * J ≤ log_absolute_value_diophantine_approximation_framework_2 (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f) / eval_split_vars_hom c t 𝒜.D) a b →
    height_bound_exists_diophantine_approximation_framework_2 e (r * J) fun l => t (.inl l)

variable (G : ℕ → ℕ)

def rational_approximation_property_with_extra_params : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g : ℕ) (r : ℝ), 0 < n →
  n + k + a + a' + κ + E + card γ + card α + card β + card σ ≤ g → main_estimates_and_descent g den →
      (∀ l, main_estimates_and_descent g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    solution_structure_number_field_height_approximation den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * normalized_norm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_over_Zp p), k < p → IsUnit (s M) →
      denominator_power_element p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      submodule_approximation_condition_number_field_p_adic_transfer_3 p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ (r * J) fun i => z (.inl (e i))

def rational_approximation_property_simplified : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → main_estimates_and_descent g den →
      (∀ l, main_estimates_and_descent g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ)
      (c : γ → 𝓞 F) z τ M,
    solution_structure_number_field_height_approximation den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ normalized_norm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_over_Zp p), k < p → IsUnit (s M) →
      decomposition_data_divisor_weight_renamings p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ (r * J) fun i => z (.inl (e i))

def matrix_nonsingularity_with_height_control : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ, C ≤ G (card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
      (∀ i, log_house (y i) ≤ Y) →
    L + Y + C * height_offset F ≤ Real.log w →
        (∀ c : μ → 𝓞 F, (∀ i, log_house (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠
        0 ∧ ∀ b i,
      log_house (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + C * height_offset F ∧
      log_house (t b) ≤ 2 * Real.log w ∧ log_house (v b i) ≤ 2 * Real.log w

def p_adic_nullstellensatz : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∃ c₀ ≤
    G (N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (witt_vector_over_Zp p)) (num : β → MvPolynomial α (witt_vector_over_Zp p)) (e : σ → α) (u : α)
    (mon : μ → σ →₀ ℕ)
    (τ : variable_index_type_number_field_p_adic_transfer α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N →
        Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
        submodule_approximation_condition_number_field_p_adic_transfer_3 p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : variable_index_type_number_field_p_adic_transfer α β μ → witt_vector_over_Zp p,
      p_adic_vanishing_condition p n 3 k' x (denominator_constraints den num e E mon) (variable_selection_map u) (coefficient_sequence a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den *
          (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def main_height_bound_proposition : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A g₀ : ℕ) (C : ℝ),
    card ζ + card φ + A ≤ g₀ → C ≤ g₀ →
  ∃ N ≤ G g₀,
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

def transfer_ideal_property_teichmuller_lift_construction : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (e B : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.nondegenerate_derivative_condition I → auxiliary_decomposition_data_height_bound_specialization.power_sum_identity_witt_vector_valuation_filtration_2 E τ →
      auxiliary_decomposition_data_height_bound_specialization.hasse_deriv_condition 𝒜 M τ ℬ →
    auxiliary_prop_for_main_result ℬ I e B δ C r ρ → auxiliary_prop_for_main_result 𝒜 I e B δ C r ρ

def lift_preservation_proposition : Prop := height_bound_monotonicity_number_field_height_approximation → ∀ G G', algebraic_independence_bounding.Lift G G' → algebraic_independence_bounding.matrix_word_data.p_adic_height_transfer G →
  algebraic_independence_bounding.matrix_word_data.specialization_degree_bound_teichmuller_lift_construction G → rational_approximation_property_with_extra_params G → rational_approximation_property_simplified G'

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
