import Proofs.number_field_p_adic
import Proofs.diophantine_approximation_heights

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.height_bound_implications.rational_point_def height_bound_monomial_system
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.V.number_field_p_adic_transfer (specialize submodule_approximation_condition_number_field_p_adic_transfer_2 decomposition_data_divisor_weight_renamings homogeneous_polynomial_vanishing_number_field_p_adic_transfer)

structure solution_size_constraints {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k B : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : 𝓞 F) :
    Prop where
  lift_scale_factor : height_bound_threshold B F ≤ ρ * J
  small : ∀ g, log_house (c g) ≤ ρ * J
  size : ∀ l, log_house (z l) ≤ τ l * J ∧ τ l ≤ k
  positive_det_nonzero_entry : eval_at_derivation c (z ∘ .inl) den ≠ 0
  rel : ∀ l, eval_at_derivation c (z ∘ .inl) den * z (.inr l) = eval_at_derivation c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ local_height_weight M ≤ k * J

def prime_existence_with_reduced_system : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k → ∃ ρ > (0 : ℝ), ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), height_bound_threshold B F ≤ ρ * J → (∀ l, log_house (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, log_house ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (local_height_weight (z (u j)) / J)) → M ≠ 0 → local_height_weight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* witt_vector_over_Zp p), IsUnit (σ M) ∧ k < p ∧
      Witt_vector_vanishing_condition p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def birational_geometry_bundle_main_implication_chain_2 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    solution_size_constraints den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * local_height_weight (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_over_Zp p), k < p → IsUnit (s M) →
      witt_denominator_power p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      submodule_approximation_condition_number_field_p_adic_transfer_2 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ (r * J) fun i => z (.inl (e i))

def filtered_submodule_main_theorem : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ : ℕ), 0 < n → 0 < k →
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    solution_size_constraints den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ local_height_weight (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_over_Zp p), k < p → IsUnit (s M) →
      decomposition_data_divisor_weight_renamings p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ (r * J) fun i => z (.inl (e i))

def approximate_inverse_element : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : 𝓞 F) (X : ℝ), g ≠ 0 → 2 * height_bound_constant_def F ≤ X →
  ∃ a : 𝓞 F, log_house a ≤ X + 1 ∧ X - 1 ≤ local_height_weight (1 + a * g)

def trace_integrality_multiplier : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ δ : 𝓞 F, δ ≠ 0 ∧ log_house δ ≤ 3 * height_bound_constant_def F ∧
  ∀ x : F, (∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) → ∃ x' : 𝓞 F, (x' : F) = δ * x

def shifted_basis_existence_property : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L → (∀ i, log_house (y i) ≤ Y) →
    L + Y + C * height_bound_constant_def F ≤ Real.log w → (∀ c : μ → 𝓞 F, (∀ i, log_house (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      log_house (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + C * height_bound_constant_def F ∧
      log_house (t b) ≤ 2 * Real.log w ∧ log_house (v b i) ≤ 2 * Real.log w

abbrev variable_index_type_number_field_p_adic_transfer (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 3 ⊕ μ ⊕ μ × μ × Bool

def constraint_polynomial_system_number_field_p_adic_transfer {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α)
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

def witt_vector_teichmuller_main : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (witt_vector_over_Zp p)) (num : β → MvPolynomial α (witt_vector_over_Zp p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : variable_index_type_number_field_p_adic_transfer α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → submodule_approximation_condition_number_field_p_adic_transfer_2 p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + G) * s ≤ γ 2 → ∀ x : variable_index_type_number_field_p_adic_transfer α β μ → witt_vector_over_Zp p,
      Witt_vector_vanishing_condition p n 3 k' x (constraint_polynomial_system_number_field_p_adic_transfer den num e E mon) (variable_selection_map u) (coefficient_sequence a G) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def scaling_bound_with_height_control : Prop := ∀ (F : Type) [Field F] [NumberField F] (ζ : Type) [Fintype ζ] (z : ζ → F) (ν : ℝ),
  ∑ i, ht (z i) + 2 * height_bound_constant_def F ≤ ν → ∃ (n : Bool → 𝓞 F) (w : Bool → ζ → 𝓞 F),
    (∀ s, n s ≠ 0 ∧ log_house (n s) ≤ ν ∧ ∀ i, (w s i : F) = n s * z i ∧ log_house (w s i) ≤ ν) ∧
    (∀ v : InfinitePlace F, (∀ i, v (z i) ≤ 1) → ν - 2 ≤ Real.log (v (n true : F))) ∧
    ∀ S : Finset (FinitePlace F), (∀ v ∈ S, ∀ i, v (z i) ≤ 1) →
      ∑ v ∈ S, -Real.log (v (n false : F)) ≤ finrank ℚ F * (2 * height_bound_constant_def F)

def existence_of_bounded_coefficients_number_field_height_approximation : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ y : φ → 𝓞 F, (∀ f, log_house (y f) ≤ (Fintype.card φ + 2) * height_bound_constant_def F) ∧
    ∀ (v : InfinitePlace F) f, v (x f) ≤ v (∑ f', y f' * x f')

def existence_of_auxiliary_elements : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ (g : φ → 𝓞 F) (U M μ : 𝓞 F), U ≠ 0 ∧ M ≠ 0 ∧ log_house M ≤ 4 * height_bound_constant_def F ∧
    (∀ a ∈ U :: μ :: (Finset.univ.toList.map g), log_house a ≤ ∑ f, ht (x f) + (Fintype.card φ + 5) * height_bound_constant_def F) ∧
    (M : F) = U * (∑ f, g f * x f + μ) ∧ ∀ (w : FinitePlace F) f, w (U * x f) ≤ 1

def ideal_norm_height_bounds : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), height_bound_constant_def F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ log_house (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ log_house (w f s i) ≤ ν) ∧
      (∀ f, log_house (y f) ≤ ν' ∧ log_house (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ log_house U ≤ N * J ∧ M ≠ 0 ∧
      log_house M ≤ N * height_bound_constant_def F ∧ log_house μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + logarithmic_height_sum_diophantine_approximation_framework_2 β a b / finrank ℚ F ≤ local_height_weight U + N * height_bound_constant_def F

def main_implication_from_schmidt : Prop := degree_function_properties → (∃ B, nonzero_reduction_uniform_bound B) → prime_existence_with_reduced_system
def mixed_embedding_approximation : Prop := approximation_property_algebraic_number_theory_minkowski → approximate_inverse_element
def different_ideal_discriminant : Prop := bounded_approximation_property_algebraic_number_theory_minkowski → trace_integrality_multiplier
def implication_to_number_field_height_approximation_2 : Prop := trace_integrality_multiplier → division_approximation_property_algebraic_number_theory_minkowski → shifted_basis_existence_property
def main_theorem_part_two_number_field_p_adic_transfer : Prop := derivation_height_bounds → witt_vector_teichmuller_main
def combined_implication_to : Prop := degree_function_properties → number_field_p_adic_transfer.house_bound_and_subadditive_height → number_field_p_adic_transfer.specialized_polynomial_coefficient_bound → prime_existence_with_reduced_system → witt_vector_teichmuller_main →
  approximate_inverse_element → shifted_basis_existence_property → birational_geometry_bundle_main_implication_chain_2
def implication_to_number_field_height_approximation_3 : Prop := degree_function_properties → number_field_p_adic_transfer.main_transfer_statement_number_field_p_adic_transfer → number_field_p_adic_transfer.specialized_polynomial_coefficient_bound → birational_geometry_bundle_main_implication_chain_2 → filtered_submodule_main_theorem
def implication_to_scaling_bound : Prop := bounded_approximation_property_algebraic_number_theory_minkowski → scaling_bound_with_height_control
def implication_to_bounded_coefficients : Prop := approximation_property_algebraic_number_theory_minkowski → existence_of_bounded_coefficients_number_field_height_approximation
def number_field_height_bounds_4 : Prop := approximation_property_algebraic_number_theory_minkowski → bounded_approximation_property_algebraic_number_theory_minkowski → existence_of_auxiliary_elements
def implication_to_uniform_bound : Prop := scaling_bound_with_height_control → existence_of_bounded_coefficients_number_field_height_approximation → existence_of_auxiliary_elements → ideal_norm_height_bounds
def final_hypothesis_chain : Prop := degree_function_properties → number_field_p_adic_transfer.house_bound_and_subadditive_height → filtered_submodule_main_theorem → ideal_norm_height_bounds → number_field_p_adic_transfer.existence_of_unit_criterion →
  number_field_p_adic_transfer.reduction_step_mod_p → height_discriminant_bounds → implies_approximation_for_degree (· = 1)

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
