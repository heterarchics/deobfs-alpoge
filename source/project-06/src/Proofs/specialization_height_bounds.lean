import Proofs.teichmuller_lift_construction
import Proofs.prime_existence_height_approx

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.height_bound_implications.shift_invariance_bounds height_bound_monomial_system
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)
open bounded_height_framework.V.number_field_p_adic_transfer (specialize submodule_approximation_condition_number_field_p_adic_transfer_2 decomposition_data_divisor_weight_renamings homogeneous_polynomial_vanishing_number_field_p_adic_transfer)
open bounded_height_framework.V.height_bound_assembly (combinatorial_data_structure ideal_witt_vector_condition)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent system_size_bound height_bound_from_witness)
open Fintype (card)

def main_estimate_condition {γ σ ν ζ φ : Type} (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (e B : ℕ) (δ C r ρ : ℝ) :
    Prop := ∀ (F : Type) [Field F] [NumberField F]
    (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    height_bound_threshold B F ≤ ρ * J → ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
    ht ϑ ≤ C * J → ring_hom_from_pq c t 𝒜.D ≠ 0 → poly_eval_via_split_hom c t ϑ 𝒜.W = 0 → (∀ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) ≠ 0) →
    (∀ (w : FinitePlace F) i, w (poly_eval_via_split_hom c t ϑ (𝒜.z (b w) i) / ring_hom_from_pq c t 𝒜.D) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (poly_eval_via_split_hom c t ϑ (𝒜.z (a v) i) / ring_hom_from_pq c t 𝒜.D) ≤ 1) →
    δ * finrank ℚ F * J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) a b →
    height_bound_exists_diophantine_approximation_framework_2 e (r * J) fun l => t (.inl l)

variable (G : ℕ → ℕ)

def existence_of_rho_for_height_bound (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.unramified_condition I →
    𝒜.decomposition_existence_witt_vector_valuation_filtration_2 I n k e → n + k + e + card γ + card σ + card ν + card ζ + card φ ≤ g → algebraic_independence_bounding.matrix_word_data.is_good_parameter g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ main_estimate_condition 𝒜 I e (G g) δ C r ρ

def prime_extraction_with_height_control : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ G (card ι + card κ + n + s + k) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), height_bound_threshold (G (card ι + card κ + n + s + k)) F ≤ ρ * J →
    (∀ l, log_house (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, log_house ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (local_height_weight (z (u j)) / J)) → M ≠ 0 → local_height_weight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* witt_vector_over_Zp p), IsUnit (σ M) ∧ k < p ∧
      Witt_vector_vanishing_condition p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def integral_witt_transfer : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g : ℕ) (r : ℝ), 0 < n →
  n + k + a + a' + κ + E + card γ + card α + card β + card σ ≤ g → main_estimates_and_descent g den → (∀ l, main_estimates_and_descent g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    solution_size_constraints den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * local_height_weight (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_over_Zp p), k < p → IsUnit (s M) →
      witt_denominator_power p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      submodule_approximation_condition_number_field_p_adic_transfer_2 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ (r * J) fun i => z (.inl (e i))

def polynomial_bound_holds : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → main_estimates_and_descent g den → (∀ l, main_estimates_and_descent g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    solution_size_constraints den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ local_height_weight (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_over_Zp p), k < p → IsUnit (s M) →
      decomposition_data_divisor_weight_renamings p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ (r * J) fun i => z (.inl (e i))

def matrix_invertibility_with_small_entries : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ, C ≤ G (card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L → (∀ i, log_house (y i) ≤ Y) →
    L + Y + C * height_bound_constant_def F ≤ Real.log w → (∀ c : μ → 𝓞 F, (∀ i, log_house (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      log_house (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + C * height_bound_constant_def F ∧
      log_house (t b) ≤ 2 * Real.log w ∧ log_house (v b i) ≤ 2 * Real.log w

def witt_coefficient_vanishing : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∃ c₀ ≤ G (N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (witt_vector_over_Zp p)) (num : β → MvPolynomial α (witt_vector_over_Zp p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : variable_index_type_number_field_p_adic_transfer α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → submodule_approximation_condition_number_field_p_adic_transfer_2 p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : variable_index_type_number_field_p_adic_transfer α β μ → witt_vector_over_Zp p,
      Witt_vector_vanishing_condition p n 3 k' x (constraint_polynomial_system_number_field_p_adic_transfer den num e E mon) (variable_selection_map u) (coefficient_sequence a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def existence_of_numerator_denominator_decomposition : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A g₀ : ℕ) (C : ℝ), card ζ + card φ + A ≤ g₀ → C ≤ g₀ →
  ∃ N ≤ G g₀,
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

def existence_of_exponent_with_height_bound : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (n k g : ℕ) (C : ℝ), implicit_function_property 𝓜 I → nondegeneracy_property 𝓜 I → system_size_bound g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (combinatorial_data_structure Φ B s)) (l D p₀ g' : ℕ) (C' r : ℝ), g + l + D + p₀ ≤ g' → C' ≤ g' → 1 ≤ g' * r →
    (∀ κ ∈ 𝒞, algebraic_independence_bounding.matrix_word_data.bounded_coefficient_property_teichmuller_lift_construction g' κ) → ideal_witt_vector_condition 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
    ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
      (a : InfinitePlace F → combinatorial_data_structure Φ B s) (b : FinitePlace F → combinatorial_data_structure Φ B s),
      height_bound_threshold (G g') F ≤ ρ * J → ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
      (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → ring_hom_from_pq c t 𝓜.dl ≠ 0 → poly_eval_via_split_hom c t ϑ 𝓜.W = 0 →
      (∀ f, ring_hom_from_pq c t 𝓜.dl * v f = poly_eval_via_split_hom c t ϑ (𝓜.el f)) →
      (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).sub_fin_succ 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).sub_fin_succ 𝓜 v u i) ≤ 1) →
      finrank ℚ F * J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun κ : combinatorial_data_structure Φ B s => κ.power_param 𝓜 l D v u) a b → height_bound_exists_diophantine_approximation_framework_2 e (r * J) t

def main_bounding_property : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (g : ℕ) (δ C : ℝ), 0 < s → implicit_function_property 𝓜 I → nondegeneracy_property 𝓜 I → system_size_bound g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
    ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), height_bound_threshold (G g') F ≤ ρ * J →
      ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
      ring_hom_from_pq c t 𝓜.dl ≠ 0 → poly_eval_via_split_hom c t ϑ 𝓜.W = 0 → (∀ f, ring_hom_from_pq c t 𝓜.dl * v f = poly_eval_via_split_hom c t ϑ (𝓜.el f)) →
      ∀ a b, δ * finrank ℚ F * J ≤ height_sum_diophantine_approximation_framework_2_2 (fun β => (v (𝓜.lattice_elem_from_scalars β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
        height_bound_exists_diophantine_approximation_framework_2 e (r * J) t

def transfer_of_height_bound : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (e B : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.unramified_condition I → auxiliary_decomposition_data_height_bound_specialization.tau_represents_power_sum E τ → auxiliary_decomposition_data_height_bound_specialization.hasse_deriv_lift_condition 𝒜 M τ ℬ →
    main_estimate_condition ℬ I e B δ C r ρ → main_estimate_condition 𝒜 I e B δ C r ρ

def lift_preserves_property_a_parametrized_height_bounds_3_2 : Prop := degree_function_properties → ∀ G G', algebraic_independence_bounding.Lift G G' → nonzero_reduction_uniform_bound G → prime_extraction_with_height_control G'
def euclidean_embedding_lattice : Prop := trace_integrality_multiplier → division_approximation_property_algebraic_number_theory_minkowski → ∀ G G', algebraic_independence_bounding.Lift G G' → matrix_invertibility_with_small_entries G'
def theorem_chain_two_diophantine_approximation_main_5 : Prop := combined_conclusion_height_bound_roth_theorem → ∀ G G', algebraic_independence_bounding.Lift G G' → witt_coefficient_vanishing G'
def lift_preserves_property_d_parametrized_height_bounds_3 : Prop := degree_function_properties → approximate_inverse_element → ∀ G G', algebraic_independence_bounding.Lift G G' → prime_extraction_with_height_control G → witt_coefficient_vanishing G →
  matrix_invertibility_with_small_entries G → algebraic_independence_bounding.matrix_word_data.specialization_height_bound_teichmuller_lift_construction G → integral_witt_transfer G'
def polynomial_bound_with_size : Prop := degree_function_properties → ∀ G G', algebraic_independence_bounding.Lift G G' → algebraic_independence_bounding.matrix_word_data.witt_vector_transfer_teichmuller_lift_construction G →
  algebraic_independence_bounding.matrix_word_data.specialization_height_bound_teichmuller_lift_construction G → integral_witt_transfer G → polynomial_bound_holds G'
def height_place_bounds : Prop := scaling_bound_with_height_control → existence_of_bounded_coefficients_number_field_height_approximation → existence_of_auxiliary_elements → ∀ G G', algebraic_independence_bounding.Lift G G' → existence_of_numerator_denominator_decomposition G'
def ideal_scaling_transfer : Prop := degree_function_properties → height_discriminant_bounds → ∀ G G', algebraic_independence_bounding.Lift G G' → polynomial_bound_holds G → existence_of_numerator_denominator_decomposition G →
  algebraic_independence_bounding.matrix_word_data.degree_one_factorization_existence G → algebraic_independence_bounding.matrix_word_data.witt_specialization_transfer G → height_bound_from_witness G → existence_of_rho_for_height_bound G' (· = 1)
def integrality_degree_monotone : Prop := degree_function_properties → transfer_of_height_bound → ∀ G G', algebraic_independence_bounding.Lift G G' → algebraic_independence_bounding.matrix_word_data.exists_integer_polynomial_satisfying_two_properties G →
  algebraic_independence_bounding.matrix_word_data.algebra_extension_with_polynomial G → algebraic_independence_bounding.matrix_word_data.ideal_membership_transfer_teichmuller_lift_construction G → existence_of_rho_for_height_bound G (· = 1) →
  existence_of_rho_for_height_bound G' fun _ => True
def iterate_bound_monotonicity : Prop := degree_function_properties → ∀ G G', algebraic_independence_bounding.Lift G G' → algebraic_independence_bounding.matrix_word_data.uniform_decomposition_with_transfer G →
  algebraic_independence_bounding.matrix_word_data.main_construction_property_teichmuller_lift_construction G → algebraic_independence_bounding.matrix_word_data.finite_cardinality_bound_teichmuller_lift_construction G → (existence_of_rho_for_height_bound G fun _ => True) → existence_of_exponent_with_height_bound G'
def lift_preserves_property_j_parametrized_height_bounds_3 : Prop := degree_function_properties → unit_group_approximation → ∀ G G', algebraic_independence_bounding.Lift G G' → algebraic_independence_bounding.matrix_word_data.ideal_decomposition_bound G →
  existence_of_exponent_with_height_bound G → main_bounding_property G'

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
