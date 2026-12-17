module
public import Proofs.gauss_sum_modulus_scaling
public import Proofs.lwe_rounding_error
public import Proofs.action_distance_zmod_shift
public import Proofs.sieve_certificate

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure

def base_height_threshold (h : ℝ) : ℝ≥0 := (2 / 5 * h).toNNReal

open Classical in
def masked_matrix_lattice_encoding_matrix_bounds (η : ℝ) (m i : ℕ) : grid_function_type := fun j k => if sieve_construction_estimates.exp_in_range_condition η k then sieve_construction_estimates.linear_decay_profile m i j k else 0

def scaled_masked_matrix (η : ℝ) (m i : ℕ) : grid_function_type := fun j k => masked_matrix_lattice_encoding_matrix_bounds η m i j k / 5

structure lattice_parameter_constraints (ce C c : ℕ) (B x : ℝ) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) : Prop where
  transcendental_adjoin_dedekind_finite : sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h
  hh : 0 < h
  hη : 0 < η
  eta_bound : η ≤ 1 / 50
  wide : integral_section_main c sc (make_decay_params h η hh hη eta_bound kl uniform_zero_bound) sc.T
  h_decay_bound_8 : ((make_decay_params h η hh hη eta_bound kl uniform_zero_bound).β * sc.T) ^ c ≤ sc.G
  main_hypothesis_implies_conclusion_main_hypothesis_bundle : zmod_equidistribution_main.sieve_condition sc
  h_decay_bound_5 : (make_decay_params h η hh hη eta_bound kl uniform_zero_bound).β⁻¹ ≤ sc.τ
  h_dim_ge_two : 2 ≤ sc.n
  ε_pos : 0 < ε
  epsilon_upper_bound_one_over_hundred : ε ≤ 1 / 10
  kappa_threshold : κ = ⌈ε⁻¹ ^ 2⌉₊
  m_pos : 1 ≤ m
  m_leq_D_n : m ≤ sc.n
  m_le_theta : (m : ℝ) ≤ Θ
  kappa_le_theta_2 : (κ : ℝ) ≤ Θ
  h_inv_eps_le_theta : ε⁻¹ ≤ Θ
  log_y_le_theta : Real.log sc.Y ≤ Θ
  hundred_le_Theta : 100 ≤ Θ
  theta_c_le_t : Θ ^ c ≤ sc.T
  c_le_theta : (C : ℝ) ≤ Θ
  h_log_bound_83 : sc.n * Real.log sc.Y ≤ Θ
  log_scale_bound : Real.log (h * sc.T) ≤ Θ
  eta_inv_bound : η⁻¹ ≤ Θ
  lattice_param_eq : uniform_zero_bound = ⌈Real.log 2 / η⌉₊
  perm_commutes_with_indexing : kl = ⌈Real.log ε⁻¹ / η⌉₊
  n_at_least_eight : ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N
  lattice_norm_exp_bound : Real.log N ≤ Θ
  h_five_n_le_r : (base_height_threshold h : ℝ) * Θ ^ C ≤ R

def lattice_parameter_constraints.extract_lattice_config {ce C c : ℕ} {B x : ℝ} {sc : sieve_parameter_context} {h η ε Θ : ℝ} {m κ kl uniform_zero_bound N R : ℕ}
    (hS : lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R) : Parameters :=
  make_decay_params h η hS.hh hS.hη hS.eta_bound kl uniform_zero_bound

def bounded_injective_encoding (C : ℕ) {κ m : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (N : ℕ) : Prop :=
  𝓔.Nonempty ∧ Function.Injective (lifted_eval 𝓔 N) ∧
    ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C

def shift_encoding_mod_q {κ m : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (N Q : ℕ) (a : is_norm_on_R2 κ m → ZMod Q) (x : lifted_state 𝓔 N) :
    is_norm_on_R2 κ m → ZMod Q :=
  fun α => a α + ((lifted_eval 𝓔 N x α : ℤ) : ZMod Q)

abbrev index_triple_type_lattice_encoding_matrix_bounds (κ N n : ℕ) : Type := (Fin κ × Fin N) × Fin (n + 1)

open Classical in
def indexed_masked_matrix {κ N : ℕ} (η : ℝ) (n : ℕ) (α : index_triple_type_lattice_encoding_matrix_bounds κ N n) : grid_function_type := fun j k =>
  if sieve_construction_estimates.exp_in_range_condition η k then sieve_construction_estimates.linear_decay_profile n α.2 j k else 0

end spectral_character_approximation.Base
