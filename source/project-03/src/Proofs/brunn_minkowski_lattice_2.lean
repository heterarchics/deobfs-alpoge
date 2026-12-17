module
public import Proofs.brunn_minkowski_inequality

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.brunn_minkowski_lattice
open Finset Fintype

def brunn_minkowski_conjecture : Prop := ∀ (K ι : Type) [Fintype ι] (A : Finset K) (Z : Finset (ι → K)) (L : ℝ),
  ((∀ z ∈ Z, ∀ i, z i ∈ A) → (∀ b, greedy_marginal_property A b → action_2 b Z ≤ L) → integral_covering_lifting A Z L) ∧
  (integral_covering_lifting A Z L → 0 ≤ L → ∀ b, greedy_marginal_property A b → ∀ (I : Finset ι) (Y : Finset K), Y ⊆ A →
    (∀ z ∈ Z, ∀ i ∈ I, z i ∈ Y) → action_2 b Z ≤ L * √(total_sum_of_squares b Y) ^ #I)

def minkowski_number_exists : Prop := ∀ (K : Type) [AddCommGroup K] (A : Finset K),
  height_bounded_by 2 A 1 ∧ ∀ n, ∃ M, height_bounded_by n A M ∧ ∀ M', height_bounded_by n A M' → M ≤ M'

def brunn_minkowski_engmaier : Prop := ∀ (K κ : Type) [AddCommGroup K] [Fintype κ] (A : Finset K) (M : ℝ), (∀ u ∈ A, -u ∈ A) →
  height_bounded_by (2 * card κ) A M → ∀ b : κ → K → ℝ, (∀ i u, 0 ≤ b i u) → ∀ T : Finset K,
    ∑ s ∈ T, restricted_product_sum A b s ^ 2 ≤ M * ∏ i, top_val (b i) A

def inductive_step_bound_brunn_minkowski_lattice : Prop := ∀ (K ι : Type) [AddCommGroup K] [Fintype ι] (A : Finset K) (l B : ℕ) (M M₀ : ℝ),
  (∀ u ∈ A, -u ∈ A) → card ι = 2 * l → height_bounded_by (2 * l) A M → height_bounded_by (2 * l - 2) A M₀ →
  ∀ (τ : Finset ι) (i : ι) (Z : Finset (ι → K)), #τ = l → i ∈ τ → zero_sum_selection A Z →
    ((∀ (σ : K) (U : Finset K), (∀ u ∈ U, ∃ z ∈ Z, ∑ j ∈ τ, z j = σ ∧ z i = u) → #U ≤ B) →
      integral_covering_lifting A Z √(B * M₀ * M)) ∧ ((∀ z ∈ Z, ∑ j ∈ τ, z j = 0) → integral_covering_lifting A Z √(M₀ * M))

open Classical in
def character_lifting_existence : Prop := ∀ (α ι C : Type) [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (μ : α → ℝ) (i₀ : ι)
  (φ : (ι → α) → ℝ) (M θ : ℝ) (m : (ι → α) → ℕ) (A : Finset α) (Z : Finset (ι → α)),
  (∀ c, 0 ≤ ω c) → ∑ c, ω c = 1 → (∀ u, 0 ≤ μ u) → (∀ z, 0 ≤ φ z) → 0 ≤ M → 0 < θ → (∀ z ∈ Z, ∀ i, z i ∈ A) →
  (∀ Y ⊆ A, ∀ Z' ⊆ Z, (∀ z ∈ Z', ∀ i, z i ∈ Y) → ∑ z ∈ Z', φ z ≤ M * (∑ u ∈ Y, μ u) ^ 2) →
  ∑ z ∈ Z, φ z * max 0 ((1 - ∑ c with ∃ i, χ c (z i) ≠ χ c (z i₀), ω c) ^ m z -
    θ⁻¹ * ∑ u ∈ A, μ u * (1 - discrepancy_weighted_sum ω χ u (z i₀)) ^ m z) ≤ M * θ * ∑ u ∈ A, μ u

def restricted_discrepancy_bound : Prop := ∀ (α ι C : Type) [Fintype ι] [Fintype C] (ω : C → ℝ) (χ : C → α → Bool) (μ : α → ℝ) (i₀ : ι)
  (φ D : (ι → α) → ℝ) (M : ℝ) (n : ℕ) (A : Finset α) (Z : Finset (ι → α)),
  (∀ c, 0 ≤ ω c) → (∀ u, 0 ≤ μ u) → (∀ z, 0 ≤ φ z) → 0 ≤ M → 0 < n → ∑ u ∈ A, μ u ≤ n →
  (∀ z ∈ Z, (∀ i, z i ∈ A) ∧ 0 < D z ∧ ∑ i, discrepancy_weighted_sum ω χ (z i) (z i₀) ≤ D z ∧
    ∑ u ∈ A with discrepancy_weighted_sum ω χ u (z i₀) ≤ 512 * n ^ 2 * D z, μ u ≤ 1 / (128 * n)) →
  (∀ Y ⊆ A, ∀ Z' ⊆ Z, (∀ z ∈ Z', ∀ i, z i ∈ Y) → ∑ z ∈ Z', φ z ≤ M * (∑ u ∈ Y, μ u) ^ 2) → ∑ z ∈ Z, φ z ≤ M / 4

def abelian_variety_data : Prop := ∀ (α : Type) (d : α → α → ℝ) (μ : α → ℝ) (θ : ℝ) (A : Finset α),
  (∀ x ∈ A, ∀ y ∈ A, d x y = d y x ∧ ∀ u ∈ A, d x y ≤ d x u + d u y) → (∀ u, 0 ≤ μ u) → 0 < θ →
    ∃ O ⊆ A, θ * #O ≤ ∑ u ∈ A, μ u ∧ ∀ x ∈ A, ∀ r : ℝ, θ ≤ ∑ u ∈ A with d u x ≤ r, μ u → ∃ o ∈ O, d x o ≤ 2 * r

def valuation_approximation_existence_brunn_minkowski_lattice : Prop := ∀ (K : Type) [Field K] (X : height_one_spectrum_data K) (A : Finset K), (∀ u ∈ A, u ≠ 0) →
  ∃ (C : Type) (_ : Fintype C) (ω : C → ℝ) (χ : C → K → Bool), (∀ c, 0 ≤ ω c) ∧
    ∀ u ∈ A, ∀ u' ∈ A, discrepancy_weighted_sum ω χ u u' = X.size (u / u')

def no_extremal_valuation_pair : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : height_one_spectrum_data K) (z : ι → K), (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 →
  ∀ p a, (∃ b ≠ a, valuation_log_val (X.val p) (z b) ≤ valuation_log_val (X.val p) (z a)) ∧ ∃ b ≠ a, valuation_log_val (X.val p) (z a) ≤ valuation_log_val (X.val p) (z b)

def good_polynomial_height_bound_transcendence : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : height_one_spectrum_data K) (z : ι → K), 2 ≤ card ι → (∀ i, z i ∈ X.Γ) →
  ∑ i, z i = 0 → ∃ I : Finset ι, #I = 2 ∧ ∀ i ∈ I, X.computable_list_length_computable_function_closure_5 z ≤ (card ι : ℝ) ^ 2 * X.size (z i)

def valuation_difference_subset_bound : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : height_one_spectrum_data K) (l : ℕ) (z : ι → K), 2 ≤ l →
  card ι = 2 * l → (∀ i, z i ∈ X.Γ) → (∀ τ : Finset ι, #τ = l → ∀ i ∈ τ, z i ≠ ∑ j ∈ τ, z j) → ∀ p a b,
    ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, |valuation_log_val (X.val p) (z a) - valuation_log_val (X.val p) (z b)| ≤
      2 * local_contribution (X.val p) (z i / ∑ j ∈ τ, z j) (z i * X.map_stab (∑ j ∈ τ, z j))

def valuation_difference_powerset_sum : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : height_one_spectrum_data K) (l : ℕ) (z : ι → K), 2 ≤ l →
  card ι = 2 * l → (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 → (∀ τ : Finset ι, #τ = l → ∀ i ∈ τ, z i ≠ ∑ j ∈ τ, z j) →
  ∀ S p a b, #{i | valuation_log_val (X.val p) (z i) ≠ 0} ≤ 2 → |valuation_log_val (X.val p) (z a) - valuation_log_val (X.val p) (z b)| ≤
    ∑ τ ∈ powersetCard l univ, ∑ i ∈ τ, X.power_param S (∑ j ∈ τ, z j) (z i) p

def main_alternative : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : height_one_spectrum_data K) (l ρ r : ℕ) (z : ι → K) (i₀ : ι) (V : ℝ)
  (S : Finset X.P), 2 ≤ l → card ι = 2 * l → (∀ i, z i ∈ X.Γ) → ∑ i, z i = 0 →
  4 * ρ * (2 * l) ^ 5 * 2 ^ (2 * l) ≤ r → 0 < V → V ≤ ρ * X.lift_to_QD (z i₀) z →
    (∃ I : Finset ι, #I = 3 ∧ V ≤ r * X.pair_indicator_product S I z) ∨
      ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, z i = ∑ j ∈ τ, z j ∨ V ≤ r * X.multivariate_eval S (∑ j ∈ τ, z j) (z i)

def sparse_covering_bound : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : height_one_spectrum_data K) (A : Finset K) (r t : ℕ) (M V : ℝ)
  (S : Finset X.P) (b : ι → K → ℝ) (Z : Finset (ι → K)), height_bounded_by (card ι) A M → greedy_marginal_property A b → zero_sum_selection A Z → 0 < V →
  0 < t → (∀ p ∉ S, total_sum_of_squares b {u ∈ A | X.size u < 2 * V ∧ valuation_log_val (X.val p) u ≠ 0} ≤ 1 / t ^ 2) →
  (∀ z ∈ Z, X.computable_list_length_computable_function_closure_5 z < 2 * V ∧ ∃ I : Finset ι, #I = 3 ∧ V ≤ r * X.pair_indicator_product S I z) →
    action_2 b Z ≤ 2 * (card ι : ℝ) ^ 3 * r / t * M * total_sum_of_squares b (X.dyadic_shell_filter A r V)

def structured_covering_bound : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : height_one_spectrum_data K) (A : Finset K) (l r q B : ℕ) (M M₀ V : ℝ)
  (S : Finset X.P) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.graded_ring_data A l q B M M₀ → card ι = 2 * l → greedy_marginal_property A b →
  zero_sum_selection A Z → 1 ≤ V → (2 * l) ^ 2 ≤ r → r ≤ q → ∑ p ∈ S, X.w p ≤ q * V →
  (∀ z ∈ Z, nonvanishing_partial_sums_brunn_minkowski_lattice l z ∧ V ≤ X.computable_list_length_computable_function_closure_5 z ∧ X.computable_list_length_computable_function_closure_5 z < 2 * V ∧
    ∃ τ : Finset ι, #τ = l ∧ ∃ i ∈ τ, z i = ∑ j ∈ τ, z j ∨ V ≤ r * X.multivariate_eval S (∑ j ∈ τ, z j) (z i)) →
    action_2 b Z ≤ (2 * l : ℕ) ^ 3 * 2 ^ (2 * l) * √(B * M₀ * M) * total_sum_of_squares b (X.dyadic_shell_filter A r V)

def rho_weighted_covering_bound : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : height_one_spectrum_data K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ V : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.graded_ring_data A l q B M M₀ → card ι = 2 * l →
  conjunction_of_bounds (2 * l) ρ r t q → greedy_marginal_property A b → zero_sum_selection A Z → 1 ≤ V →
  (∀ z ∈ Z, nonvanishing_partial_sums_brunn_minkowski_lattice l z ∧ V ≤ X.computable_list_length_computable_function_closure_5 z ∧ X.computable_list_length_computable_function_closure_5 z < 2 * V ∧ V ≤ ρ * X.lift_to_QD (z i₀) z) →
    action_2 b Z ≤ upper_bound_exponential_bound (2 * l) r t B M M₀ * total_sum_of_squares b (X.dyadic_shell_filter A r V)

def relaxed_rho_covering_bound : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : height_one_spectrum_data K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.graded_ring_data A l q B M M₀ → card ι = 2 * l →
  conjunction_of_bounds (2 * l) ρ r t q → greedy_marginal_property A b → zero_sum_selection A Z →
  (∀ z ∈ Z, nonvanishing_partial_sums_brunn_minkowski_lattice l z ∧ 2 * X.computable_list_length_computable_function_closure_5 z ≤ ρ * (1 + X.lift_to_QD (z i₀) z)) →
    action_2 b Z ≤ √(B * M₀ * M) + upper_bound_exponential_bound (2 * l) r t B M M₀ * ((r + 2) * (2 * l : ℕ))

def uniform_rho_covering_bound : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (X : height_one_spectrum_data K) (A : Finset K) (l ρ r t q B : ℕ)
  (M M₀ : ℝ) (i₀ : ι) (b : ι → K → ℝ) (Z : Finset (ι → K)), X.graded_ring_data A l q B M M₀ → card ι = 2 * l →
  conjunction_of_bounds (2 * l) ρ r t q → greedy_marginal_property A b → zero_sum_selection A Z → ∀ o ∈ X.Γ,
  (∀ z ∈ Z, nonvanishing_partial_sums_brunn_minkowski_lattice l z ∧ 2 * X.lift_to_QD o z ≤ ρ * (1 + X.lift_to_QD (z i₀) z)) →
    action_2 b Z ≤ √(B * M₀ * M) + upper_bound_exponential_bound (2 * l) r t B M M₀ * ((r + 2) * (2 * l : ℕ))

def parameter_constraints_germ_weight_and_complexity_bounds : Prop := ∀ n : ℕ, 4 ≤ n → conjunction_of_bounds n (2050 * n ^ 3) (2 ^ (10 * n)) (2 ^ (26 * n)) (2 ^ (60 * n)) ∧
  1024 * n ^ 6 * 2 ^ (10 * n) * (2 ^ (10 * n) + 2) ≤ 2 ^ (26 * n) ∧
  2 ^ n + 128 * n ^ 2 * (1 + n ^ 4 * 2 ^ n * (2 ^ (10 * n) + 2)) ≤ 2 ^ (26 * n)

def main_bound_with_sqrt : Prop := ∀ (K : Type) [Field K] (X : height_one_spectrum_data K) (A : Finset K) (l B : ℕ) (M M₀ : ℝ),
  X.graded_ring_data A l (2 ^ (120 * l)) B M M₀ → 1 ≤ B → height_bounded_by (2 * l) A (M / 2 + 2 ^ (52 * l) * √(B * M₀ * M))

def approx_pair_approximation_spec_factorization : Prop := ∀ (K : Type) [Field K] (X : height_one_spectrum_data K) (A : Finset K) (l B : ℕ), (∀ u ∈ A, u ∈ X.Γ) →
  (∀ u ∈ A, -u ∈ A) → 1 ≤ l → 1 ≤ B → X.bounded_family_operations (2 ^ (120 * l)) B → height_bounded_by (2 * l) A ((2 ^ (120 * l) * B) ^ l : ℕ)

def implication_brunn_minkowski_to_inductive_step : Prop := brunn_minkowski_engmaier → inductive_step_bound_brunn_minkowski_lattice
def implication_weighted_to_restricted_discrepancy : Prop := character_lifting_existence → restricted_discrepancy_bound
def implication_no_extremal_valuation_to_good_polynomial : Prop := no_extremal_valuation_pair → good_polynomial_height_bound_transcendence
def implication_no_extremal_valuation_to_powerset_sum : Prop := no_extremal_valuation_pair → valuation_difference_powerset_sum
def prop_lift_preservation_f : Prop := valuation_difference_subset_bound → valuation_difference_powerset_sum → main_alternative
def brunn_minkowski_implies_sparse_covering : Prop := brunn_minkowski_conjecture → sparse_covering_bound
def brunn_minkowski_inductive_good_poly_implies_structured_covering : Prop := brunn_minkowski_conjecture → inductive_step_bound_brunn_minkowski_lattice → good_polynomial_height_bound_transcendence → structured_covering_bound
def trichotomy_sparse_structured_implies_rho_weighted : Prop := main_alternative → sparse_covering_bound → structured_covering_bound → rho_weighted_covering_bound
def brunn_minkowski_inductive_rho_implies_relaxed_rho : Prop := brunn_minkowski_conjecture → inductive_step_bound_brunn_minkowski_lattice → rho_weighted_covering_bound → relaxed_rho_covering_bound
def relaxed_rho_implies_valuation_subring : Prop := relaxed_rho_covering_bound → uniform_rho_covering_bound
def long_chain_to_main_sqrt_bound : Prop := brunn_minkowski_conjecture → inductive_step_bound_brunn_minkowski_lattice → restricted_discrepancy_bound → abelian_variety_data → valuation_approximation_existence_brunn_minkowski_lattice → parameter_constraints_germ_weight_and_complexity_bounds → uniform_rho_covering_bound → main_bound_with_sqrt
def minkowski_number_and_main_bound_implies_symmetric_set_bound : Prop := minkowski_number_exists → main_bound_with_sqrt → approx_pair_approximation_spec_factorization

end valuation_height_bounds_3.brunn_minkowski_lattice
