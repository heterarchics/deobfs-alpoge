import Proofs.iterated_map_growth
import Proofs.rational_approximation_lift
import Proofs.tower_exponent_bounds

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.height_bound_implications.shift_invariance_bounds height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)
open bounded_height_framework.V.number_field_p_adic_transfer (specialize submodule_approximation_condition_number_field_p_adic_transfer_3 decomposition_data_divisor_weight_renamings homogeneous_polynomial_vanishing_number_field_p_adic_transfer)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent height_growth_bound_algebraic_independence_bounding lift_chain_structure)
open Fintype (card)

variable (a : ℕ) (G : ℕ → ℕ)

def prop_main_bound_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ) (J : ℝ),
  card ι + card κ + n + s ≤ y → y ≤ k → 0 < n → (k + 2) ^ G y * height_bound_function_number_field_height_approximation (G y) F ≤ J →
    nonzero_element_reduction_property F ι κ n s k ((k + 2) ^ G y) J

def main_persistence_hypothesis : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), height_bound_function_number_field_height_approximation (G (card ι + card κ + n + s)) F ≤ ρ * J →
    (∀ l, log_house (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, log_house ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normalized_norm (z (u j)) / J)) → M ≠ 0 → normalized_norm M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* witt_vector_over_Zp p), IsUnit (σ M) ∧ k < p ∧
      p_adic_vanishing_condition p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def rational_function_persistence : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k b a' κ E g Q : ℕ) (r : ℝ),
  card σ ≤ a → 0 < n → n + k + b + a' + κ + E + card γ + card α + card β + card σ ≤ g → main_estimates_and_descent g den →
  (∀ l, main_estimates_and_descent g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    solution_structure_number_field_height_approximation den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ b * normalized_norm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_over_Zp p), k < p → IsUnit (s M) →
      denominator_power_element p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      submodule_approximation_condition_number_field_p_adic_transfer_3 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ (r * J) fun i => z (.inl (e i))

def rational_function_persistence_variant : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ g Q : ℕ) (r : ℝ),
  card σ ≤ a → 0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → main_estimates_and_descent g den →
  (∀ l, main_estimates_and_descent g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    solution_structure_number_field_height_approximation den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ normalized_norm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_over_Zp p), k < p → IsUnit (s M) →
      decomposition_data_divisor_weight_renamings p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ (r * J) fun i => z (.inl (e i))

def inductive_decomposition_scheme (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → n + card σ ≤ a →
    𝒜.nondegenerate_derivative_condition I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I c → decomposition_existence_property 𝒜 p n k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → algebraic_independence_bounding.matrix_word_data.is_good_parameter g 𝒜 → 1 ≤ g * δ → C ≤ g → 1 ≤ (Q + 1) * r →
      ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ equal_sums_powers_main.auxiliary_prop_for_main_result 𝒜 I e (G g) δ C r ρ

def prop_height_bound_statement : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : auxiliary_structure_system_frame γ s Φ Unit) I (𝒞 : computation_structure Φ η ψ ζ) (n g Q : ℕ), is_basis_x g 𝓜 I → 𝒞.size_parameter_class g → 0 < s → 0 < n → n + s ≤ a →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I c → nonvanishing_with_curtis_presentation 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * height_bound_function_number_field_height_approximation (G g) F ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) → ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I c →
    graded_valuation_witt_vectors.unit_solution_condition 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g * J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.indicator_map v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.indicator_map v u (f₁ w) i) ≤ 1) →
    finrank ℚ F * J ≤ g * log_absolute_value_diophantine_approximation_framework_2 (𝒞.power_param v u) f₀ f₁ → height_bound_exists_diophantine_approximation_framework_2 (G g) (J / (Q + 1)) t

def prop_inductive_framework_statement_field_jacobian_criterion_main_2 : Prop := ∀ n b : ℕ, 0 < n → n ≤ b →
  paired_orthogonality.parametric_property_universal (fun F _ _ ι κ _ _ => nonzero_element_reduction_property F ι κ) (paired_orthogonality.tower_exponent_bound_main_estimates_and_descent n) n b (paired_orthogonality.auxiliary_nat_function_param_n_a n b)

def prop_implication_base_to_main : Prop := prop_inductive_framework_statement_field_jacobian_criterion_main_2 → induction_scheme_wrapper_number_field_approximation_and_witt_vectors prop_main_bound_statement
def g_prime_lower_bounds : Prop := induction_scheme_wrapper_number_field_approximation_and_witt_vectors equal_sums_powers_main.matrix_nonsingularity_with_height_control ∧ induction_scheme_wrapper_number_field_approximation_and_witt_vectors equal_sums_powers_main.p_adic_nullstellensatz ∧ induction_scheme_wrapper_number_field_approximation_and_witt_vectors equal_sums_powers_main.main_height_bound_proposition
def step_base_to_main : Prop := height_bound_monotonicity_number_field_height_approximation → ∀ a G G', field_lifting_and_implicit_function a G G' → prop_main_bound_statement G → main_persistence_hypothesis G'
def step_algebra_to_rational : Prop := height_bound_monotonicity_number_field_height_approximation → inverse_approximation_element → ∀ a G G', field_lifting_and_implicit_function a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) →
  main_persistence_hypothesis G → equal_sums_powers_main.p_adic_nullstellensatz G → equal_sums_powers_main.matrix_nonsingularity_with_height_control G → algebraic_independence_bounding.matrix_word_data.specialization_degree_bound_teichmuller_lift_construction G → rational_function_persistence a G'
def step_rational_variant : Prop := height_bound_monotonicity_number_field_height_approximation → ∀ a G G', field_lifting_and_implicit_function a G G' → algebraic_independence_bounding.matrix_word_data.p_adic_height_transfer G →
  algebraic_independence_bounding.matrix_word_data.specialization_degree_bound_teichmuller_lift_construction G → rational_function_persistence a G → rational_function_persistence_variant a G'
def step_input_to_final : Prop := height_bound_monotonicity_number_field_height_approximation → den_clearing_bound → ∀ a G G', field_lifting_and_implicit_function a G G' → rational_function_persistence_variant a G →
  equal_sums_powers_main.main_height_bound_proposition G → algebraic_independence_bounding.matrix_word_data.linear_degree_factorization G → input_hypothesis G → algebraic_independence_bounding.matrix_word_data.specialization_degree_bound_teichmuller_lift_construction G → height_growth_bound_algebraic_independence_bounding G →
  inductive_decomposition_scheme a G' (· = 1)
def graph_property_chain_with_triviality : Prop := height_bound_monotonicity_number_field_height_approximation → equal_sums_powers_main.transfer_ideal_property_teichmuller_lift_construction → ∀ a G G', field_lifting_and_implicit_function a G G' → algebraic_independence_bounding.matrix_word_data.axiom_polynomial_existence G →
  algebraic_independence_bounding.matrix_word_data.existence_of_reduced_system G → ideal_persistence a G → inductive_decomposition_scheme a G (· = 1) → inductive_decomposition_scheme a G' fun _ => True
def prop_implication_to_height_bound : Prop := height_bound_monotonicity_number_field_height_approximation → height_bound_assembly.height_bound_via_place_decomposition_height_bound_assembly → ∀ a G G', field_lifting_and_implicit_function a G G' → decomposition_with_curtis a G →
  algebraic_structure_existence G → (inductive_decomposition_scheme a G fun _ => True) → prop_height_bound_statement a G'

structure cover_data_structure : Prop where
  bound_with_fin_indices : prop_implication_base_to_main
  field : g_prime_lower_bounds
  wide : step_base_to_main
  seq_elem : step_algebra_to_rational
  polynomial_bound_implies_main : step_rational_variant
  bounded_degree_polynomial_representation_height_integrality_etal : step_input_to_final
  cover : graph_property_chain_with_triviality
  formula : prop_implication_to_height_bound

variable {a} in
theorem main_covering_result (s : cover_data_structure) (bound_with_fin_indices : prop_inductive_framework_statement_field_jacobian_criterion_main_2) (lift_scale_factor : height_bound_monotonicity_number_field_height_approximation) (cancel : inverse_approximation_element)
    (denominator : den_clearing_bound) (lifts : equal_sums_powers_main.transfer_ideal_property_teichmuller_lift_construction) (sizes : height_bound_assembly.height_bound_via_place_decomposition_height_bound_assembly) (f_is_additive : good_function_property_number_field_approximation_and_witt_vectors)
    (function_growth_bounds : iterate_bound_on_shifted_value) (height : induction_scheme_wrapper_number_field_approximation_and_witt_vectors height_growth_bound_algebraic_independence_bounding) (witt_poly_alg_hom : induction_scheme_wrapper_number_field_approximation_and_witt_vectors algebraic_independence_bounding.matrix_word_data.specialization_degree_bound_teichmuller_lift_construction)
    (main_nonvanishing_estimate : induction_scheme_wrapper_number_field_approximation_and_witt_vectors algebraic_independence_bounding.matrix_word_data.p_adic_height_transfer) (jacobian_like_matrix : induction_scheme_wrapper_number_field_approximation_and_witt_vectors algebraic_independence_bounding.matrix_word_data.linear_degree_factorization) (input : induction_scheme_wrapper_number_field_approximation_and_witt_vectors input_hypothesis)
    (weights : induction_scheme_wrapper_number_field_approximation_and_witt_vectors algebraic_independence_bounding.matrix_word_data.axiom_polynomial_existence) (base : induction_scheme_wrapper_number_field_approximation_and_witt_vectors algebraic_independence_bounding.matrix_word_data.existence_of_reduced_system) (cover : induction_scheme_wrapper_number_field_approximation_and_witt_vectors algebraic_structure_existence)
    (bounded_coefficient_condition : ideal_persistence a (step_three a 5)) (family : decomposition_with_curtis a (step_three a 6)) :
    lift_chain_structure (step_three a 7) (prop_height_bound_statement a) := by
  have up : ∀ i, field_lifting_and_implicit_function a (step_three a i) (step_three a (i + 1)) := fun _ => relation_between_iterates_number_field_approximation_and_witt_vectors f_is_additive (Nat.lt_succ_self _)
  have leaf : ∀ {P}, induction_scheme_wrapper_number_field_approximation_and_witt_vectors P → ∀ j, P (step_three a (j + 1)) := fun h j => h a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors f_is_additive j.succ_pos)
  have grow_function : ∀ b Q, step_three a 2 (b + Q) ≤ (Q + 2) ^ step_three a 2 b := fun b Q => by
    have := function_growth_bounds a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have st := s.seq_elem lift_scale_factor cancel a _ _ (up 2) grow_function
    (s.wide lift_scale_factor a _ _ (up 1) (leaf (s.bound_with_fin_indices bound_with_fin_indices) 0)) (leaf s.field.2.1 1) (leaf s.field.1 1) (leaf witt_poly_alg_hom 1)
  have valuation_subalgebra_aeval := s.bounded_degree_polynomial_representation_height_integrality_etal lift_scale_factor denominator a _ _ (up 4) (s.polynomial_bound_implies_main lift_scale_factor a _ _ (up 3) (leaf main_nonvanishing_estimate 2) (leaf witt_poly_alg_hom 2) st)
    (leaf s.field.2.2 3) (leaf jacobian_like_matrix 3) (leaf input 3) (leaf witt_poly_alg_hom 3) (leaf height 3)
  exact fun _ h => s.formula lift_scale_factor sizes a _ _ (step_eq_top_beyond_bound f_is_additive h) family (leaf cover 5)
    (s.cover lift_scale_factor lifts a _ _ (up 5) (leaf weights 4) (leaf base 4) bounded_coefficient_condition valuation_subalgebra_aeval)

end bounded_height_framework.field_jacobian_criterion_main
