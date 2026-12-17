import Proofs.coprime_log_inequality
import Proofs.admissible_approximation_framework
import Proofs.iterated_power_growth_bound
import Proofs.bounded_height_growth_framework
import Proofs.base_case_lift_transfer
import Proofs.cell_measurable_ops
import Proofs.transference_struct
import Proofs.indexed_element_transference
import Proofs.graded_index_bound_transference
import Proofs.family_reindex_expansion
import Proofs.hilbert_nullstellensatz_core
import Proofs.graded_ideal_witt_constructions
import Proofs.schwarz_lemma_nullstellensatz
import Proofs.hilbert_nullstellensatz_scale_factor
import Proofs.filtration_submodule_def
import Proofs.alg_hom_submodule_membership
import Proofs.parametric_integral_rename
import Proofs.graded_ideal_membership
import Proofs.witt_vector_filtration
import Proofs.witt_filtration_frobenius
import Proofs.scaled_monomial_transform
import Proofs.witt_vector_endomorphism
import Proofs.witt_vector_evaluation
import Proofs.witt_vector_variables
import Proofs.house_value_properties
import Proofs.house_function_bounds
import Proofs.algebraic_height_properties
import Proofs.monomial_degree_bounds
import Proofs.house_bound_embeddings
import Proofs.height_log_norm_identity
import Proofs.ideal_factor_multiplicity
import Proofs.log_height_subadditive
import Proofs.constant_shift_index
import Proofs.smooth_curve_polynomials
import Proofs.witt_vector_valuation_rename
import Proofs.witt_congruence_pair
import Proofs.pair_smooth_curve_def
import Proofs.valuation_measure_bounds
import Proofs.homogeneous_poly_involution
import Proofs.weight_bound_inductive_estimates
import Proofs.parameter_size_bounds
import Proofs.inequality_chain_bound
import Proofs.sieve_inequality_chain
import Proofs.energy_zeta_bound
import Proofs.sieve_zeta_multiplicative
import Proofs.polynomial_inequality_chain
import Proofs.sieve_separation_bound
import Proofs.prime_interval_power_bound
import Proofs.opaque_prop_instance
import Proofs.power_bound_geometric_decay
import Proofs.monotone_bounded_height
import Proofs.schanuel_sieving_mono
import Proofs.valuation_approximation_framework
import Proofs.polynomial_vanishing_bounds

namespace bounded_height_framework.adelic_transcendence_setup
open E
def exponent_bound_formula_diophantine_complexity_bounds (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 *
    (s + 2))
def diophantine_expression (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2

def linear_index (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ linear_index j
def scaled_j (j : ℕ) : ℕ := 600 * j
def stdBasis_2 (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def composite_bound_a (j : ℕ) : ℕ := 10 * stdBasis_2 j * (2 * linear_index j + 5)
def composite_bound_b (j : ℕ) : ℕ := 2 * composite_bound_a j + 77 * stdBasis_2 j
def size (j : ℕ) : ℕ := auxiliary_degree_bound_diophantine_complexity_bounds (scaled_j j) (composite_bound_b j)
    (weighted_degree_support.bound_r_m_N 2 (depth j) (composite_bound_b j))
def auxiliary_bound_B_diophantine_complexity_bounds (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  B (3 * scaled_j j + 5) 2 (depth j + 1) (size j) + 2
end bounded_height_framework.adelic_transcendence_setup

noncomputable section
namespace bounded_height_framework.adelic_transcendence_setup
open E entropy_decomposition_determinant

def uniform_finiteness_property (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a →
      Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k →
        C ι κ φ n s k (F a s n k) (F a s n k)

def preserves_multisorted_complexity_diophantine_complexity_bounds : Prop := ∀ F, uniform_finiteness_property main_pigeonhole_condition F → uniform_finiteness_property witt_vector_submodule_bounds (diophantine_expression F)

def size_exponential_bound : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def diophantine_approximation_property_diophantine_complexity_bounds_2 : Prop := ∀ n B x : ℕ, B ≤ diophantine_approximation_height_bounds.dense_subring_structure_construction 2 x → coprime_log_inequality_property (n + 2) B →
  diophantine_approximation_height_bounds.abc_conjecture_variant (1 / (n + 1)) (diophantine_approximation_height_bounds.dense_subring_structure_construction 3 (x + 1) : ℕ)
def log_inequality_bound_diophantine_complexity_bounds (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def ramsey_type_statement : Prop := ∀ A C : ℕ, 0 < A →
    (∀ j, 2 ≤ j → ∃ B ≤ diophantine_approximation_height_bounds.dense_subring_structure_construction 2 (A * j + C), coprime_log_inequality_property j B) →
  log_inequality_bound_diophantine_complexity_bounds A (A + C + 1 : ℕ)

end bounded_height_framework.adelic_transcendence_setup
