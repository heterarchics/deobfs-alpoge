import Proofs.diophantine_height_bounds_7
import Proofs.polynomial_height_bound_3
import Proofs.tower_exp_approximation
import Proofs.homogeneous_vanishing_bounds
import Proofs.geometric_decay_bounds
import Proofs.polynomial_resultant_bounds
import Proofs.exponential_bound_expressions
import Proofs.index_type_labels
import Proofs.minkowski_degree_bounds
import Proofs.root_height_bounds_6
import Proofs.height_nonnegativity_bounds
import Proofs.infinite_place_shift_bound
import Proofs.cubic_bound_height
import Proofs.linear_diff_operator
import Proofs.root_height_bounds_2
import Proofs.counting_function_homogeneity
import Proofs.poly_coefficient_map_commute

namespace bounded_height_framework.diophantine_height_bounds
open D E

def scaled_bound_function (r n M : ℕ) : ℕ := hilbert_nullstellensatz_core.recursive_bound n (r * M)
def complexity_bound_formula_diophantine_height_bounds_3 (r c f s : ℕ) : ℕ := r + c + s * f + s * r + 1
def iterated_bound_function_diophantine_height_bounds_3 (b n k : ℕ) : ℕ := 2 * k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity b n (20 * k ^ 4)
def polynomial_growth_bound_diophantine_height_bounds_3 (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def scaled_triple_iterate (b k : ℕ) : ℕ := (2 * k + 2) ^ (7 * b + 13)
def base_quadratic_expression (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)
def composed_polynomial_bound : ℕ → ℕ → ℕ → ℕ :=
  combined_degree_bound_root_height_bounds_3 (combined_height_function (composite_bound_param_root_height_bounds_3 base_quadratic_expression) cubic_bound_function)
    (combined_counting_function (composite_degree_bound_root_height_bounds_3 base_quadratic_expression) helper_nat_expression) (degree_bound_formula_root_height_bounds_3_2 base_quadratic_expression)
def intermediate_degree_bound_value (a N d : ℕ) : ℕ := combined_degree_bound_bounded_height_framework (bound_scaled_by_degree a N d)
def scaled_intermediate_bound (a N d : ℕ) : ℕ := scaled_triple_iterate (24 * d + 28) (diophantine_approximation_main_4.scaled_k_pow8 (intermediate_degree_bound_value a N d))
def power_of_scaled_intermediate (a N d : ℕ) : ℕ := iterated_bound_function_diophantine_height_bounds_3 (24 * d + 28) 2 (scaled_intermediate_bound a N d)
def ceiling_bound (a N d : ℕ) : ℕ := (polynomial_growth_bound_diophantine_height_bounds_3 (power_of_scaled_intermediate a N d) + 1) * scaled_intermediate_bound a N d
def ratio_mod_p (a N d : ℕ) : ℕ := composed_polynomial_bound a N d * ((ceiling_bound a N d + 1 + 1) * intermediate_degree_bound_value a N d + 1)
def shift (a N d : ℕ) : ℕ := max (max (scale_params.def_Q_bound 2 (power_of_scaled_intermediate a N d)) (ceiling_bound a N d))
  ((10 ^ 4 * intermediate_degree_bound_value a N d ^ 8 * (ceiling_bound a N d + 1)) ^ 2)

end bounded_height_framework.diophantine_height_bounds

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds
open E entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section Calculus
open MvPolynomial hilbert_nullstellensatz_core

def polynomial_vanishing_criterion_diophantine_height_bounds_3 : Prop := ∀ (r n M p : ℕ) [Fact p.Prime], scaled_bound_function r n M < p →
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : computable_with_exp_bound K fun _ : Fin r => n),
    0 < θ → N ≤ M * θ → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 N →
    (∀ ω : Fin r → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ scaled_bound_function r n M) → Q ∈ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K ω) 1 θ) → Q = 0

def implies_degree_bound : Prop := polynomial_vanishing_criterion_diophantine_height_bounds_3 → weighted_degree_support.auxiliary_vanishing_condition_B scaled_bound_function

def tensor_rank_bound_prop : Prop := ∀ (T : problem_data) (b : ℕ), T.problem_valid → (∀ l, T.τ l ≤ 1) → Fintype.card T.ι * T.n ≤ b →
  prime_extraction_property_approximation_framework T (scale_params.def_Q_bound T.n (iterated_bound_function_diophantine_height_bounds_3 b T.n T.k)) (polynomial_growth_bound_diophantine_height_bounds_3 (iterated_bound_function_diophantine_height_bounds_3 b T.n T.k))

structure tendsto_cubic_bound (r b n s k R : ℕ) : Prop where
  sigma_tendsto_at_top : 100 * k ^ 3 + 24 ≤ R
  count : growth_factor_expr k s s / R < (base_scale_factor k s / 2) ^ b
  theta : 3 ≤ base_scale_factor k s * R
  clamped_quantized_step : scaled_bound_function r n (ceil_ratio_k k s) < R
  log : (k + 1 : ℝ) * Real.log ((block_count_with_ceil r n k s + 2) * (k + 1)) + 2 ≤ inverse_twelve_k_sq k / k * R
  feasible_set_def : (k + 2) ^ s * ((1 + (scaled_bound_function r n (ceil_ratio_k k s) + 1) ^ r) + 4) ≤ R

def multivariate_vanishing_result : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k b R J₀ Q : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    complexity_bound_formula_diophantine_height_bounds_3 (Fintype.card ι) (Fintype.card κ) (Fintype.card φ) s * n ≤ b → tendsto_cubic_bound (Fintype.card ι) b n s k R →
    (∀ T : problem_data, T.problem_valid → (∀ l, T.τ l ≤ 1) → Fintype.card T.ι * T.n ≤ b → T.n = n → T.k = R → prime_extraction_property_approximation_framework T J₀ Q) →
    multivariate_polynomial_vanishing_approximation_framework ι κ φ n s k (max J₀ ((Q + 1) * R)) ((Q + 1) * R)

def implies_multivariate_result : Prop := weighted_degree_support.auxiliary_vanishing_condition_B scaled_bound_function → multivariate_vanishing_result

def special_case_constraints : Prop := ∀ r b k : ℕ, 1000 ≤ k → r ≤ k → 3 * r ≤ b → 1 ≤ b → tendsto_cubic_bound r b 2 1 k (scaled_triple_iterate b k)

def tensor_complexity_bound_diophantine_height_bounds_3_3 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    multivariate_polynomial_vanishing_approximation_framework (diophantine_approximation_main_4.index_type_v1 ι φ s) (diophantine_approximation_main_4.index_type_v2 κ φ s) φ n s (diophantine_approximation_main_4.scaled_k_pow8 k) J₀ Q →
    witt_vector_submodule_bounds ι κ φ n s k (max J₀ ((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2)) (Q + 1)

def universal_witt_vector_nullspace_bound : Prop := ∀ a N d : ℕ,
  number_field_smoothness d (Fin 5) (Fin 2) 2 1 (D.bound_scaled_by_degree a N d) (shift a N d) ((ceiling_bound a N d + 1 + 1) * intermediate_degree_bound_value a N d)

def main_implication_chain_to_witt_bound : Prop := tensor_rank_bound_prop → multivariate_vanishing_result → special_case_constraints → tensor_complexity_bound_diophantine_height_bounds_3_3 → oracle_property combined_degree_bound_bounded_height_framework → universal_witt_vector_nullspace_bound
end Calculus

section Field
open NumberField Polynomial D
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

def auxiliary_prop_3 (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F), matrix_step_function_data_structure a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((c a N d * (Q + 1) : ℕ) : ℝ) * complexity_measure_root_height_bounds_3 G α β lam < diophantine_approximation_height_bounds.ht t → (J₀ : ℝ) ≤ diophantine_approximation_height_bounds.ht t →
    ∃ (J : ℝ) (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (h_index_construction : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ h_index_construction ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ h_index_construction * wt a l * J ∧ h_index_construction * wt a l ≤ 1 / 5) ∧
      (∀ i, (valuation_subring_ring_hom_quadratic_adjoin_valuation index_type_b_index_type_construction m0 i).totalDegree ≤ bound_scaled_by_degree a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((valuation_subring_ring_hom_quadratic_adjoin_valuation index_type_b_index_type_construction m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (valuation_subring_ring_hom_quadratic_adjoin_valuation index_type_b_index_type_construction m0 i) = 0) ∧
      negation_vector (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * bound_intermediate a N * h_index_construction : ℝ) + 1 / bound_scaled_by_degree a N d ≤ (bound_intermediate a N + 1 : ℕ) * (negation_vector (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ negation_vector M ≤ bound_scaled_by_degree a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ¬ (p : ℤ) ∣ M → bound_scaled_by_degree a N d < p →
        ∃ (α' β' : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (h_poly_witness : analytic_growth_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), monic_homogeneous_degree_structure a N (index_type_b_index_type_construction.map (MvPolynomial.map σ)) ∧
          hensel_type_irreducibility_structure a N ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_vector_constant_coeff)) α' β' h_poly_witness ∧
          MvPolynomial.eval ![0, 1] (residue_map_abbrev ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_vector_constant_coeff))
            (derivative ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_vector_constant_coeff)))) ≠ 0 ∧
          MvPolynomial.eval ![witt_vector_constant_coeff (σ (z 0)), witt_vector_constant_coeff (σ (z 2))]
            (residue_map_abbrev ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_vector_constant_coeff))
              (derivative ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_vector_constant_coeff)))) ≠ 0 ∧
          witt_vector_constant_coeff (σ (z 0)) ≠ 0 ∧ witt_vector_constant_coeff (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l)) (valuation_subring_ring_hom_quadratic_adjoin_valuation (index_type_b_index_type_construction.map (MvPolynomial.map σ)) (σ m0) q) = 0

def resultant_height_implication_chain : Prop := resultant_height_bound_statement base_quadratic_expression → bounded_height_solution_existence_root_height_bounds_3 cubic_bound_function → auxiliary_prop_3 composed_polynomial_bound

def auxiliary_prop_5 : Prop := auxiliary_prop_3 composed_polynomial_bound → p_adic_criterion_hypothesis_root_height_bounds_3_2 → multi_ring_hom_criterion → universal_witt_vector_nullspace_bound →
  ∀ a N d, height_bound_for_diophantine_solutions a N d (ratio_mod_p a N d) (shift a N d)
end Field

section height_data_structure_scheme_height_bounds
def auxiliary_prop_6 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → intermediate_degree_bound_value a N d ≤ (15 * a * N * d) ^ 36 ∧
  48 * d + 56 ≤ diophantine_approximation_main_4.scaled_k_pow8 (intermediate_degree_bound_value a N d) ∧ 2 * diophantine_approximation_main_4.scaled_k_pow8 (intermediate_degree_bound_value a N d) + 2 ≤ (15 * a * N * d) ^ 288
def auxiliary_prop_7 : Prop := ∀ b R : ℕ, 52 ≤ b → (2 * b) ^ (7 * b) ≤ R → iterated_bound_function_diophantine_height_bounds_3 b 2 R ≤ R ^ (602 * b ^ 2)
def concrete_numerical_bound_check : Prop := 200 * expanded_bound 2000 2 ^ 2 ≤ 11 * 10 ^ 25
def auxiliary_prop_9 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → composed_polynomial_bound a N d ≤ (15 * a * N * d) ^ 40
def auxiliary_prop_10 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d →
  ratio_mod_p a N d ≤ (15 * a * N * d) ^ (10 ^ 13 * d ^ 3) ∧ shift a N d ≤ (15 * a * N * d) ^ (10 ^ 38 * d ^ 3)
def auxiliary_prop_11 : Prop := auxiliary_prop_6 → auxiliary_prop_7 → concrete_numerical_bound_check → auxiliary_prop_9 → auxiliary_prop_10
end height_data_structure_scheme_height_bounds

def auxiliary_prop_12 : Prop :=
  (∀ a N d, height_bound_for_diophantine_solutions a N d (ratio_mod_p a N d) (shift a N d)) → auxiliary_prop_10 → height_bound_with_explicit_constants_diophantine_height_bounds_3
def squarefree_polynomial_height_bound_implication : Prop := D.squarefree_height_bound_condition (fun _ m => m + 2) → height_bound_with_explicit_constants_diophantine_height_bounds_3 → height_bound_squarefree_power
def mv_polynomial_roots_height_bound_implication : Prop := D.mv_polynomial_height_bound_condition (fun N => 100 * (N + 1) ^ 6) → height_bound_with_explicit_constants_diophantine_height_bounds_3 → height_bound_mv_polynomial_roots

end bounded_height_framework.diophantine_height_bounds
