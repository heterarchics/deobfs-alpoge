module
public import Proofs.automorphism_energy
public import Proofs.height_function_structure
public import Proofs.field_galois_filtration
public import Proofs.field_valuation_data

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure sieve_data_structure_lattice_approximation_and_height_bounds (g : Parameters) (n R : ℕ) (approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L)) (ϑ : ℝ) where
  S : ℕ → (L ≃ₐ[ℚ] L) → CoefficientData g
  l : ℕ → ℕ
  Lw : ℕ → ℕ
  phi_factorization : ∀ r τ' i, (S r τ').φ i = 1
  f_eval_valuation_le_one : ∀ r τ' i, (S r τ').f i ≤ n
  nonzero_neq_implies_zero : ∀ τ' i, (S 0 τ').f i = 0
  weight_formula_mid_range : ∀ r < R, Real.exp ((Lw r : ℝ) * g.η) ≤ ϑ
  pow_is_valid_configuration : ∀ r < R, ∀ i, (S (r + 1) (approximation_step_frobenius_approximation_convergence r)).f i =
    (S r (approximation_step_frobenius_approximation_convergence r)).f i + if l r ≤ i ∧ i < l r + Lw r then 1 else 0
  frobenius_stability : ∀ r < R, ∀ τ', τ' ≠ approximation_step_frobenius_approximation_convergence r → (S (r + 1) τ').f = (S r τ').f

def sieve_data_structure_lattice_approximation_and_height_bounds.weighted_step_function {g : Parameters} {n R : ℕ} {approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ} (C : sieve_data_structure_lattice_approximation_and_height_bounds g n R approximation_step_frobenius_approximation_convergence ϑ) (r : ℕ) : bounded_measurable_function L :=
  fun τ' => (C.S r τ').iterative_join

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {nat_matrix_to_real : ℕ} {B : ℝ}

def build_moment_sequence_via_range (ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B) (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) (a : ℕ → bounded_measurable_function L) : w.W.M.F :=
  span_of_finset_pairwise (Finset.range G.n) fun k => ℛ.sieve_map_definition (a (G.n - k)) (G.modulus_exponent_shifted k) (G.X k)

def build_moment_sequence_via_M (ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B) (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) (a : ℕ → bounded_measurable_function L) : w.W.M.F :=
  span_of_finset_pairwise (Finset.range G.n) fun k => ℛ.sieve_map_definition (a (G.n - k)) (G.M k) fun o => basis_repr_to_zmod (w.basis_poly_term 1) (G.M k) (G.lambda_at_least_100 k o)

structure auxiliary_hypotheses_structure (w : main_construction_data_additive_combinatorics_sieve L) (G : field_data_structure_field_valuation_galois (w.basis_poly_term 1) w.supported_by_K_only) (c : ℕ) (sc : sieve_parameter_context) (g : Parameters) (p₀ : place_type_measure_minkowski_constructions L)
    (approximation_step_frobenius_approximation_convergence : ℕ → (L ≃ₐ[ℚ] L)) : Prop where
  beta_T_bounds : w.full_approximation_property_field_sieve_construction c sc g
  p_eq_q : p₀.1.P = G.q₀
  h_vanish_2 : ∀ k < G.n, p₀.1.ι (approximation_step_frobenius_approximation_convergence (G.n - 1 - k) • G.π k) = 0
  q_le_two_x : ((G.q₀ : ℕ) : ℝ) ≤ sc.T
  card_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T
  tendsto_bound : sc.T ^ c ≤ (G.u : ℝ)
  cubic_bound_inequality_2 : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / G.u ≤ sc.τ
  exists_good_approximation : ∀ P ∈ sc.ω.S,
    4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.field_R_bound : ℝ) ≤ sc.τ / 8
  cubic_bound_inequality_3 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (G.field_R_bound : ℝ)
  size_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.field_R_bound : ℕ) : ℝ) ≤ sc.T

end spectral_character_approximation.lattice_approximation_and_height_bounds
