module
public import Proofs.galois_sieve_construction
public import Proofs.field_sieve_construction
public import Proofs.sieve_density_frobenius
public import Proofs.interval_indicator_sum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def scaled_config_compatibility (w : main_construction_data_additive_combinatorics_sieve L) (c₁ k : ℕ) (sc : sieve_parameter_context) (g : Parameters) (sc' : sieve_parameter_context) : Prop :=
  sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ k ∧
    sc'.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc'.τ ∧ sc'.τ ≤ (sc'.T ^ c₁)⁻¹ ∧
    sc'.e = (sc'.T ^ c₁)⁻¹ ∧ sc'.T ^ c₁ * sc.e ≤ sc'.e ∧
    sc'.T ^ c₁ * sc.G ≤ sc'.G ∧ (g.β * sc'.T) ^ c₁ ≤ sc'.G ∧ w.full_approximation_property_field_sieve_construction c₁ sc' g

structure large_construction_data (w : main_construction_data_additive_combinatorics_sieve L) (c c₁ k : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (bounding_function_computation_height_and_lattice_definitions : κ → ℕ)
    [∀ α, NeZero (bounding_function_computation_height_and_lattice_definitions α)] (rho_image_in_ball_2 : ℕ) [NeZero rho_image_in_ball_2] where
  sc : sieve_parameter_context
  sc₁ : sieve_parameter_context
  g : Parameters
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  beta_T_bounds : w.full_approximation_property_field_sieve_construction c sc g
  eta_lower_bound_2 : sc.T⁻¹ ≤ g.η
  σ : L ≃ₐ[ℚ] L
  q₀ : Nat.Primes
  p₀ : place_type_measure_minkowski_constructions L
  proj_p_eq_q : p₀.1.P = q₀
  frob_density_one : (q₀ : ℕ) ∈ totally_split_primes_set L
  q_le_two_x : (q₀ : ℝ) ≤ sc.T
  card_le : (Fintype.card κ : ℝ) ≤ sc.T
  Lp : ℕ
  amf_construction : κ → flat_sequence g Lp
  iA : κ → ℕ
  exponential_map_definition : κ → ℕ
  lower_monotone_in_level : g.K ≤ 2 * Lp
  exp_upper_bound_4 : Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T)
  tiles : ∀ α, Lp ≤ iA α ∧ iA α ≤ exponential_map_definition α ∧ exponential_map_definition α ≤ g.K
  amf_construction_eq : ∀ α i, iA α ≤ i → i < exponential_map_definition α → (amf_construction α).amf_construction i = 1
  h_amf_zero : ∀ α i, exponential_map_definition α ≤ i → (amf_construction α).amf_construction i = 0
  construction_degree_le : ∀ α, (amf_construction α).n ≤ sc.n
  Qs : Finset Nat.Primes
  h_good_bounds : ∀ Q ∈ Qs, good_function_structure_probabilistic_independence_bounds L Q ∧ Q ≠ q₀ ∧ (Q : ℝ) ≤ sc.T ∧
    ∀ α, 3 * (g.β * Real.exp (exponential_map_definition α * g.η)) ≤ Q * (g.β * Real.exp (iA α * g.η))
  u : κ → ℕ
  v' : κ → ℕ
  v₁ : ℕ
  z : ℝ
  bounding_formula : ∀ α, bounding_function_computation_height_and_lattice_definitions α = w.m0 * (∏ Q ∈ Qs, (Q : ℕ)) * u α * v₁
  rho_image_in_ball : ∀ α, rho_image_in_ball_2 = bounding_function_computation_height_and_lattice_definitions α * v' α
  tendsto_bound : ∀ α, sc.T ^ c * (q₀ : ℝ) ^ ((((amf_construction α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤ u α
  t_pow_c_le_v1 : sc.T ^ c ≤ (v₁ : ℝ)
  h_approx_bound_27 : sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ)
  card_log_bound_5 : (Fintype.card w.D : ℝ) * Real.log rho_image_in_ball_2 ≤ z
  kappa_z_bound : z ≤ sc.T
  approx_condition : ∀ α, w.field_sieve_data sc₁ 1 (bounding_function_computation_height_and_lattice_definitions α) (g.interval_indicator_sum (iA α) (exponential_map_definition α))
  JB : ∀ α, w.field_sieve_data sc σ rho_image_in_ball_2 ((amf_construction α).truncated_indicator_sum (iA α))
  R : ℝ
  derivative_extension_analytic : ℝ
  derivation_basis_derivation_wronskian_galois_invariance : ℝ
  ε : ℝ
  multi_sieve_quality_2 : w.multi_sieve_quality approx_condition R derivative_extension_analytic ε
  sieve_quality : w.multi_sieve_quality JB R derivation_basis_derivation_wronskian_galois_invariance ε
  h_one_le_r : 1 ≤ R
  h_rc_le_beta : R ^ c ≤ g.β
  derivative_bound_2 : derivative_extension_analytic ≤ sc.G
  wronskian_bound : derivation_basis_derivation_wronskian_galois_invariance ≤ sc.G
  epsilon_nonneg : 0 ≤ ε
  epsilon_upper_bound_one_over_hundred : ε ≤ 1
  Ps : Finset (place_type_measure_minkowski_constructions L)
  frobenius_condition : ∀ p ∈ Ps, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧ w.supported_by_K_only < (p.1.P : ℕ) ∧
    ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ sc.T ∧
    (∀ α, 16 * (g.β * Real.exp (exponential_map_definition α * g.η)) ≤ (p.1.P : ℕ) * (g.β * Real.exp (iA α * g.η))) ∧ p.1.P ∉ Qs
  s : κ → place_type_measure_minkowski_constructions L → ℝ
  minkowski_construction : place_type_measure_minkowski_constructions L → ℝ
  s_bounded : ∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T
  infl_s_le_iterate : ∀ α p, s α p ≤ minkowski_construction p
  galois_approx_nonneg : ∀ p, 0 ≤ minkowski_construction p
  a₂ : ℝ
  beta_ratio_le : g.β / sc.T ≤ a₂
  a2_le_gbeta_t : a₂ ≤ g.β * sc.T
  exp_upper_bound_2 : ∀ α, g.β * Real.exp (exponential_map_definition α * g.η) ≤ a₂
  sc' : sieve_parameter_context
  scale_params : sieve_parameter_context
  scale_params_2 : sieve_parameter_context
  scale_params_4 : sieve_parameter_context
  inner' : scaled_config_compatibility w c₁ 20 sc g sc'
  scaled_config_compat : scaled_config_compatibility w c₁ k sc g scale_params_2
  n₁' : scale_params.n = 1
  ω₁' : scale_params.ω = sc'.ω
  T₁' : scale_params.T = sc'.T
  e₁' : scale_params.e = sc'.e
  τ₁' : scale_params.τ = sc'.τ
  galois_group_eq : scale_params.G = sc'.G
  lo_eq_sc : scale_params.lo = sc'.lo
  Y₁' : scale_params.Y = sc'.Y
  n_eq_one : scale_params_4.n = 1
  omega_eq : scale_params_4.ω = scale_params_2.ω
  t_eq_2 : scale_params_4.T = scale_params_2.T
  e_field_eq : scale_params_4.e = scale_params_2.e
  tau_eq : scale_params_4.τ = scale_params_2.τ
  g_eq_2 : scale_params_4.G = scale_params_2.G
  lo_eq_field : scale_params_4.lo = scale_params_2.lo
  y_eq : scale_params_4.Y = scale_params_2.Y
  N : ℕ
  ratio_pos_x : 0 < N
  n_at_least_eight : sc'.T ^ c₁ ≤ N
  lattice_norm_exp_bound : (N : ℝ) ≤ sc'.T ^ c₁ + 1

end additive_combinatorics_sieve.Field.field_galois_approximation
