import Proofs.gauss_valuation_rank

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module Set
open scoped NNReal

def cone_data_cone_fundamental_theory : Prop := ∀ m : ℕ, ∃ q : Fin m → ℝ≥0, (∀ i, q i ≠ 0) ∧ ∀ β : Fin m → ℤ, ∏ i, q i ^ β i = 1 → β = 0

def valuation_filter_convergence_property : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [IsAlgClosed F] (m : ℕ) (x : Fin m → M)
  (v : Valuation M ℝ≥0), Algebra.IsAlgebraic (adjoin F (range x)) M → valuation_trivial_on_base_valuation_implication_chain_2 F v → (∀ i, x i ≠ 0) →
    (∀ β : Fin m → ℤ, ∏ i, v (x i) ^ β i = 1 → β = 0) → (∀ u, v u = 1 → ∃ c, v (u - algebraMap F M c) < 1) ∧
      ∀ u, u ≠ 0 → ∃ (e : ℕ) (β : Fin m → ℤ), 0 < e ∧ v u ^ e = ∏ i, v (x i) ^ β i

def prime_approximation_evaluation : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (v : Valuation M ℝ≥0), valuation_trivial_on_base_valuation_implication_chain_2 F v →
  (∀ u, v u = 1 → ∃ c, v (u - algebraMap F M c) < 1) → ∀ (d : ℕ) (f : Fin d → M), LinearIndependent F f →
    ∃ g : Fin d → M, (∀ i, g i ∈ Submodule.span F (range f)) ∧ (∀ i, g i ≠ 0) ∧ Function.Injective fun i => v (g i)

def frame_unbounded_filtration : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [IsAlgClosed F] (m : ℕ) (x : Fin m → M),
  alg_indep_finite_dim F x → ∃ X : Finset M, adjoin_is_algebraic_valuation_implication_chain_2 F X ∧ valuation_growth_condition_valuation_implication_chain_2 F m X

def binomial_coefficient_bound_valuation_implication_chain_2 : Prop := ∀ m d α : ℕ, (∀ p₀ : ℕ, ∃ p ≥ p₀, d * p ^ m ≤ α * (p + m).choose m) → m.factorial * d ≤ α

def polynomial_growth_inequality_valuation_implication_chain_2 : Prop := ∀ (r c : ℕ) (α β θ : ℝ), 0 ≤ α → 0 ≤ β → θ < α - (r + 1) * β → ∀ n₀ : ℕ, ∃ n ≥ n₀,
  θ * (n + c : ℕ) ^ (r + 1) <
    (r + 1).factorial * (α * (n + (r + 1)).choose (r + 1) - (n + c : ℕ) * (β * (n + c + r).choose r))

def index_function_comparison : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (r : ℕ) (I : (Fin (r + 1) → Finset M) → ℕ),
  bounded_invariant F I → ∀ A B, adjoin_is_algebraic_valuation_implication_chain_2 F A → adjoin_is_algebraic_valuation_implication_chain_2 F B → ∃ c : ℕ, ∀ n : ℕ, ∃ d : ℕ,
    compatibility_condition_extension_data_boundedness F (bounded_set_by_valuation_function F ((n + c) • (norm_of_finset id A - norm_of_finset id B))) d ∧ I (fun _ => A) * (n + (r + 1)).choose (r + 1) ≤
      d + (n + c) * (I (Fin.cons B fun _ => A) * (n + c + r).choose r)

def scaled_difference_membership : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (r : ℕ) (I : (Fin (r + 1) → Finset M) → ℕ),
  bounded_invariant F I → ∀ X A B, adjoin_is_algebraic_valuation_implication_chain_2 F X → valuation_growth_condition_valuation_implication_chain_2 F (r + 1) X → adjoin_is_algebraic_valuation_implication_chain_2 F A → adjoin_is_algebraic_valuation_implication_chain_2 F B → ∀ θ : ℝ, 0 ≤ θ →
    θ < I (fun _ => A) - (r + 1) * (I (Fin.cons B fun _ => A) : ℝ) → ∀ n₀ : ℕ, ∃ n ≥ n₀,
      n • (norm_of_finset id A - norm_of_finset id B) ∈ algebraic_independence_bounding F ∧ ∃ A', adjoin_is_algebraic_valuation_implication_chain_2 F A' ∧ n • (norm_of_finset id A - norm_of_finset id B) + norm_of_finset id X - norm_of_finset id A' ∈ algebraic_independence_bounding F ∧
        ∀ A'', adjoin_is_algebraic_valuation_implication_chain_2 F A'' → norm_of_finset id A'' = norm_of_finset id A' → θ * n ^ (r + 1) ≤ I fun _ => A''

def inter_implies_pair : Prop := ∀ (G : Type) [AddCommGroup G] (C valuation_subring_integrality_condition_def : Set G) (r : ℕ) (I : (Fin (r + 1) → G) → ℝ),
  Inter C valuation_subring_integrality_condition_def I → multilinear_invariant C valuation_subring_integrality_condition_def I

def derivation_kernel_norm_inequality : Prop := ∀ (G : Type) [AddCommGroup G] (C valuation_subring_integrality_condition_def : Set G) (r : ℕ) (I : (Fin (r + 1) → G) → ℝ),
  Inter C valuation_subring_integrality_condition_def I → Pair C valuation_subring_integrality_condition_def r fun A B => I (Fin.cons B fun _ => A)

def order_discriminant_nonvanishing_property : Prop := ∀ (G : Type) [AddCommGroup G] (C valuation_subring_integrality_condition_def : Set G) (r : ℕ) (l : G → G → ℝ) (X : G), sieve_data_bundle C valuation_subring_integrality_condition_def r l X →
  ∀ P ∈ C, ∀ N ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ valuation_subring_integrality_condition_def → ∃ ω : ℝ, 0 < ω ∧
    (∀ η > 0, ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ valuation_subring_integrality_condition_def ∧ (ω - η) * k ^ (r + 1) ≤ l A A) ∧
      ∀ A ∈ C, ∀ B ∈ C, ∀ k : ℕ, 0 < k → k • (P - N) - (A - B) ∈ valuation_subring_integrality_condition_def → l A A - (r + 1) * l A B ≤ ω * k ^ (r + 1)

def cone_support_smoothness : Prop := ∀ r : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ (G : Type) [AddCommGroup G] (C valuation_subring_integrality_condition_def : Set G) (l : G → G → ℝ) (X : G),
  sieve_data_bundle C valuation_subring_integrality_condition_def r l X → ∀ P ∈ C, ∀ N ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ valuation_subring_integrality_condition_def →
    ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ valuation_subring_integrality_condition_def ∧ k * (l A P - l A N) ≤ κ * l A A

def monomial_key : Prop := ∀ r : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∀ (G : Type) [AddCommGroup G] (C valuation_subring_integrality_condition_def : Set G) (l : G → G → ℝ) (X : G),
  sieve_data_bundle C valuation_subring_integrality_condition_def r l X → ∀ P ∈ C, ∀ N ∈ C, ∀ H ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ valuation_subring_integrality_condition_def →
    (∀ A ∈ C, τ * l A H ≤ l A P - l A N) → ∃ n : ℕ, 0 < n ∧ n • (P - N - H) ∈ valuation_subring_integrality_condition_def

def base_change_mth_power : Prop := ∀ (G : Type) [AddCommGroup G] (C valuation_subring_integrality_condition_def : Set G) (r : ℕ) (l : G → G → ℝ) (X : G), sieve_data_bundle C valuation_subring_integrality_condition_def r l X →
  ∀ P ∈ C, ∀ N ∈ C, ∀ H ∈ C, ∀ ε : ℝ, 0 < ε → (∀ A ∈ C, ε * l A H ≤ l A P - l A N) → ∃ n : ℕ, n • (P - N) - H ∈ valuation_subring_integrality_condition_def

def analytic_inequality_bounds : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] [IsAlgClosed F] (r : ℕ)
  (x : Fin (r + 1) → M), alg_indep_finite_dim F x → ∃ l X, sieve_data_bundle (Cone F (M := M)) (algebraic_independence_bounding F) r l X ∧ ∀ φ ∈ Cone F (M := M),
    ∃ (η : Finset M → ℝ) (γ : ℝ), is_height_function F η ∧ 0 < γ ∧ ∀ B, adjoin_is_algebraic_valuation_implication_chain_2 F B → l φ (norm_of_finset id B) = γ * η B

def bounded_to_subring : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] [IsAlgClosed F],
  (⊤ : IntermediateField F M).FG → ∀ (P N H Z : Finset M) (ε : ℝ), 0 < ε → adjoin_is_algebraic_valuation_implication_chain_2 F H →
    (∀ η, is_height_function F η → ε * η H ≤ η P - η N) → ∃ n : ℕ, n • (norm_of_finset id P - norm_of_finset id N) - norm_of_finset id Z ∈ algebraic_independence_bounding F

def pairwise_independent_alias : Prop := pairwise_independent
def diophantine_approximation_bound_alias_valuation_implication_chain_2_2 : Prop := gauss_valuation_existence
def implication_chain_valuation_implication_chain_2 : Prop := counting_bound_axioms.algebraic_valuation_extension → gauss_valuation_existence → valuation_interpolation_property
def is_admissible_path_alias : Prop := exact_normal_structure
def valuation_dominance_alias : Prop := val_subring_condition
def combined_axioms_imply_rank_characterization_valuation_implication_chain_2_3 : Prop := combined_axioms_bundle → rank_function_characterization
def local_implication_double_b : Prop := gauss_valuation_existence → local_division_axiom
def main_log_height_bound : Prop := local_division_axiom → matrix_reduction_step
def weighted_sum_change_implies_valuation_bound_step : Prop := matrix_reduction_step → valuation_bound_induction_step_valuation_implication_chain_2
def valuation_interpolation_implies_bound_setup : Prop := valuation_interpolation_property → valuation_bound_induction_setup
def lift_from_setup_hypotheses : Prop := Lift
def transcendence_degree_bound_alias_valuation_implication_chain_2_2 : Prop := valuation_filter_properties
def bounded_dependence_growth : Prop := valuation_filter_properties → matroid_extension
def implication_prop_f_g_to_i : Prop := approximate_valuation_extension
def perturbation_property_chain : Prop := Lift → ext_compatibility_structure
def triple_implication_a : Prop := valuation_filter_properties → approximate_valuation_extension → ext_compatibility_structure → independent_pair_structure
def inter_independence_condition : Prop := matroid_extension → approximate_valuation_extension → independent_pair_structure → Indep
def lift_implies_permutation_invariant_degree : Prop := Lift → perm_invariant_degree
def prop_c_alias_implication : Prop := theta_map_rational_linear
def alias_bounded_multiset_injection : Prop := bounded_multiset_injection
def quadruple_implication_a : Prop := val_subring_condition → theta_map_rational_linear → bounded_multiset_injection → main_arithmetic_geometry_results
def inter_implication_j : Prop := counting_bound_axioms.algebraic_valuation_extension → pairwise_independent → not_algebraically_independent_wrt_bound
def transcendence_bound_implies_algebraic_transfer : Prop := valuation_filter_properties → transcendental_algebraic_transfer
def triple_implication_d : Prop := not_algebraically_independent_wrt_bound → transcendental_algebraic_transfer → valuation_resultant_size
def triple_implication_e : Prop := combined_axioms_bundle → conjecture_bundle_reduced_basis_valuation → transcendental_relfinrank_log_formula
def alias_alg_closed_galois_relative_rank : Prop := alg_closed_relfinrank_galois_index
def group_relindex_homomorphism_formula_prop : Prop := group_relindex_homomorphism_formula
def is_additive_surjective_map_prop : Prop := surjective_pair_condition
def alias_basic_axioms_prop : Prop := alg_closed_relfinrank_galois_index → group_relindex_homomorphism_formula → surjective_pair_condition → index_type_resolution_approximation_system
def prop_c_valuation_implication_chain_2 : Prop := transcendental_relfinrank_log_formula → index_type_resolution_approximation_system → transcendental_degree_log_proportionality
def prop_d_valuation_implication_chain_2 : Prop := Indep → valuation_resultant_size → transcendental_degree_log_proportionality → admissibility_conditions_scheme_height_bounds
def prop_i_field_extension_valuation : Prop := valuation_bound_induction_step_valuation_implication_chain_2 → valuation_bound_induction_setup → Lift → Indep → perm_invariant_degree → main_arithmetic_geometry_results → admissibility_conditions_scheme_height_bounds → entropy_structure
def multiplicative_independence_prop : Prop := cone_data_cone_fundamental_theory
def prop_g_valuation_implication_chain_2 : Prop := pairwise_independent → valuation_filter_convergence_property
def implies_multi_hypothesis_d : Prop := pairwise_independent → prime_approximation_evaluation
def three_prop_implies : Prop := pairwise_independent → valuation_interpolation_property → exact_normal_structure → cone_data_cone_fundamental_theory → valuation_filter_convergence_property → prime_approximation_evaluation → frame_unbounded_filtration
def binomial_coefficient_bound_prop : Prop := binomial_coefficient_bound_valuation_implication_chain_2
def polynomial_growth_inequality_prop : Prop := polynomial_growth_inequality_valuation_implication_chain_2
def index_function_comparison_prop : Prop := index_function_comparison
def prop_m_valuation_implication_chain_2 : Prop := exact_normal_structure → binomial_coefficient_bound_valuation_implication_chain_2 → polynomial_growth_inequality_valuation_implication_chain_2 → index_function_comparison → scaled_difference_membership
def inter_implies_pair_prop : Prop := inter_implies_pair
def single_hypothesis_implies_b : Prop := inter_implies_pair → derivation_kernel_norm_inequality
def order_prop_3_order_weight_and_properties_3 : Prop := order_discriminant_nonvanishing_property
def order_discriminant_implies_bounded_difference : Prop := order_discriminant_nonvanishing_property → cone_support_smoothness
def bounded_difference_implies_monomial_key : Prop := cone_support_smoothness → monomial_key
def hypothesis_to_opaque_result_2 : Prop := monomial_key → base_change_mth_power
def implication_chain_to_main_conjecture_and_valuation_frame_4 : Prop := exact_normal_structure → val_subring_condition → rank_function_characterization → entropy_structure → frame_unbounded_filtration → scaled_difference_membership → derivation_kernel_norm_inequality → analytic_inequality_bounds
def alternative_eight_prop_implication_chain : Prop := pairwise_independent → exact_normal_structure → val_subring_condition → rank_function_characterization → matroid_extension → base_change_mth_power → analytic_inequality_bounds → bounded_to_subring
def pair_prop_dual : Prop := pairwise_independent → bounded_to_subring → Dual

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
