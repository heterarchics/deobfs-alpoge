module

public import Proofs.spectral_sieve_data
public import Proofs.flat_indicator_diophantine
public import Proofs.spectral_sum_expansion

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}

namespace sieve_data_spectral_character_approximation

variable (tendsto_to_zero_transverse_tendsto)

def a₀ : ℝ := tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x

def field_access (b : Fin tendsto_to_zero_transverse_tendsto.I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fiber_sum_of_weighted_function L tendsto_to_zero_transverse_tendsto.η tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure tendsto_to_zero_transverse_tendsto.start tendsto_to_zero_transverse_tendsto.ψ b

def log_sq_ceiling : ℕ := ⌈tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2⌉₊

def scaled_x_squared : ℝ := 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 * tendsto_to_zero_transverse_tendsto.a₀

def prime_scaled_bound (p : place_type_measure_minkowski_constructions L) : ℝ := tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.a₀ / (p.1.P : ℕ)

end sieve_data_spectral_character_approximation

def main_structure_spectral_character_approximation.good_vector_condition_spectral_character_approximation (E : main_structure_spectral_character_approximation L) (m : ℕ) (s : ℝ) (v : main_structure_spectral_character_approximation.weight_function_type L) : Prop :=
  (∀ τ j d, v τ j d ≤ 1) ∧ (∀ τ j d, m ≤ d → v τ j d = 0) ∧ (∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) ∧
    bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function v) ∧
    ∃ f : main_structure_spectral_character_approximation.quotient_valid_sections L, (∀ τ j, f τ j ≤ m) ∧ (∀ τ k μ, E.weighted_step_function v τ k μ ≤ E.mk_word f τ k μ) ∧
      ∀ V, E.fiber_sum f V ≤ m / 2


namespace full_sieve_construction

variable (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework)

def log_q_zero : ℝ := Real.log R.q₀

def chain_module_at_index : ℕ := grid_index_bound R.rescaled_eta R.log_q_zero

abbrev irreducible_complex_representation_data : Type := Fin tendsto_to_zero_transverse_tendsto.N ⊕ (Fin tendsto_to_zero_transverse_tendsto.I × Fin R.chain_module_at_index)

def index_to_component : R.irreducible_complex_representation_data → Fin tendsto_to_zero_transverse_tendsto.I
  | .inl ν => tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν
  | .inr bi => bi.1

def S : R.irreducible_complex_representation_data → (L ≃ₐ[ℚ] L) → ℝ → ℝ
  | .inl ν => fun τ u => stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u
  | .inr bi => indexed_windowed_function R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access bi.1) bi.2

def augmented_basis_function (b : Fin tendsto_to_zero_transverse_tendsto.I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := tendsto_to_zero_transverse_tendsto.field_access b + box_expand R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access b)

def construct_height_function (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) : tendsto_to_zero_transverse_tendsto.w.W.M.F :=
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  span_of_finset_pairwise Finset.univ fun k => R.ℛ.sieve_map_definition (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)) tendsto_to_zero_transverse_tendsto.q (X k)

def q' : ℕ := Q ^ R.r' * R.q₀ ^ tendsto_to_zero_transverse_tendsto.sc.n

def auxiliary_linear_combination_independence_sieve_construction (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q') :
    R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q :=
  fun k => tendsto_to_zero_transverse_tendsto.w.elementary_row_map 1 (X k) fun o => -tendsto_to_zero_transverse_tendsto.w.twisted_module_map 1 (full_theorem_hypotheses_bundle (R.index_to_component k)) o

def wrapped_auxiliary_combination (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q') : tendsto_to_zero_transverse_tendsto.w.W.M.F :=
  kernel_quotient_path_construction tendsto_to_zero_transverse_tendsto.w.W fun o => fun k => R.auxiliary_linear_combination_independence_sieve_construction X full_theorem_hypotheses_bundle k o

def complexity_bound_independence_sieve_construction : ℝ := Fintype.card R.irreducible_complex_representation_data * Fintype.card tendsto_to_zero_transverse_tendsto.w.D * Real.log tendsto_to_zero_transverse_tendsto.q

def zmod_two (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q') : tendsto_to_zero_transverse_tendsto.w.W.M.F :=
  kernel_quotient_path_construction tendsto_to_zero_transverse_tendsto.w.W fun o => ((fun b => basis_repr_to_zmod (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (Q ^ R.r') (tendsto_to_zero_transverse_tendsto.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o)), fun k => R.auxiliary_linear_combination_independence_sieve_construction X full_theorem_hypotheses_bundle k o)

end full_sieve_construction

namespace full_sieve_construction

variable (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework)

instance q_prime_ne_zero : NeZero R.q' := ⟨by
  unfold q'; exact mul_ne_zero (pow_ne_zero _ R.prime_q.ne_zero) (pow_ne_zero _ R.q0_prime.ne_zero)⟩


def large_primes_in_support : Finset (place_type_measure_minkowski_constructions L) := R.supp.filter fun p => K₀ < (p.1.P : ℕ)

def special_primes_in_support : Finset (place_type_measure_minkowski_constructions L) := R.supp.filter fun p => (p.1.P : ℕ) = Q



def convolution_like_def (p : place_type_measure_minkowski_constructions L) (hp : p ∈ R.supp) (v : Fin tendsto_to_zero_transverse_tendsto.I → main_structure_spectral_character_approximation.weight_function_type L) (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q)
    (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q') : tendsto_to_zero_transverse_tendsto.w.W.M.F :=
  span_of_finset_pairwise Finset.univ (fun b => (R.depends_on p hp).A • R.ℛ.sieve_map_definition ((R.depends_on p hp).weighted_step_function (v b)) R.q' (full_theorem_hypotheses_bundle b)) ⊞₂
    (tendsto_to_zero_transverse_tendsto.prime_scaled_bound p).toNNReal • R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle

def scaled_auxiliary_measure (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q') : tendsto_to_zero_transverse_tendsto.w.W.M.F :=
  tendsto_to_zero_transverse_tendsto.scaled_x_squared.toNNReal • R.zmod_two X full_theorem_hypotheses_bundle

def flat_coefficient_extraction (p : place_type_measure_minkowski_constructions L) (hp : p ∈ R.supp) (b : Fin tendsto_to_zero_transverse_tendsto.I) : main_structure_spectral_character_approximation.quotient_valid_sections L := fun τ j =>
  ∑ k ∈ Finset.univ.filter (fun k => R.index_to_component k = b), (R.depends_on p hp).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k) τ j

def independence_condition_independence_sieve_construction (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q') : Prop :=
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  uniform_random_variable fun o => ((fun k => X k o), fun b => full_theorem_hypotheses_bundle b o)

end full_sieve_construction

namespace full_sieve_construction

variable (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework)

def min_as_double_indicator_sum : Finset R.supp := R.supp.attach.filter fun p => K₀ < (p.1.1.P : ℕ)

def special_primes_attached : Finset R.supp := R.supp.attach.filter fun p => (p.1.1.P : ℕ) = Q

abbrev L' (p : R.supp) : main_structure_spectral_character_approximation L := R.depends_on p.1 p.2

end full_sieve_construction

end spectral_character_approximation
