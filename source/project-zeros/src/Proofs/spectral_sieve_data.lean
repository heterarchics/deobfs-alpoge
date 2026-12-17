module

public import Proofs.galois_sieve_bound
public import Proofs.large_sieve_condition
public import Proofs.spectral_approximation_main
public import Proofs.height_function_structure
public import Proofs.windowed_grid_function
public import Proofs.galois_field_decomposition

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

structure sieve_data_spectral_character_approximation (β₀ A a : ℝ) (c : ℕ) (B : ℝ) where
  x : ℝ
  η : ℝ
  K : ℕ
  w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L
  sc : sieve_parameter_context
  h : ℝ
  q : ℕ
  q_ne_zero_2 : NeZero q
  N : ℕ
  I : ℕ
  block_diagonal_matrix_house_bound_infrastructure : Fin N → Fin I
  start : Fin N → ℕ
  num : Fin N → ℕ
  ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ
  D : ℝ
  J : ∀ ν : Fin N, w.valuation_lifting sc ((fun _ => q) ν) fun τ' =>
    grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (shifted_reversed_index K (start ν) (ψ ν τ'))) h η
  eta_lower_bound_2 : x ^ (-a) ≤ η
  eta_bound_7 : η ≤ 1 / 50
  frame_K_transformation : (K : ℝ) * η = Real.log x
  transcendental_adjoin_dedekind_finite : galois_siegel_lemma_conditions w c B x sc h
  x_sq_log_bound : x ^ 2 ≤ Real.log q
  log_cubic_upper_bound_nested_product_and_log_cubic_bounds : Real.log q ≤ 2 * x ^ 2
  lattice_norm_exp_bound : (N : ℝ) ≤ x ^ a
  principal_ideal_in_integral_closure : (I : ℝ) ≤ x ^ a
  fiber_card_bound_2 : ∀ b, ((Finset.univ.filter fun ν => block_diagonal_matrix_house_bound_infrastructure ν = b).card : ℝ) ≤ x
  psi_upper_bound : ∀ ν τ j, ψ ν τ j ≤ num ν
  num_le : ∀ ν, (num ν : ℝ) ≤ x
  ψ_zero : ∀ ν τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ ν τ j = 0
  sup_exp_bound_upper_bound : ∀ ν, (start ν : ℝ) * η + β₀ ≤ Real.log x
  reduced_matrix_construction : ∀ ν ν', ν ≠ ν' → block_diagonal_matrix_house_bound_infrastructure ν = block_diagonal_matrix_house_bound_infrastructure ν' → ∀ τ, (∃ j, ψ ν τ j ≠ 0) → (∃ j, ψ ν' τ j ≠ 0) →
    (start ν : ℝ) * η + β₀ < start ν' * η ∨ (start ν' : ℝ) * η + β₀ < start ν * η
  large_sieve_cond : @large_sieve_condition L _ _ _ w (Fin N) _ _ sc (fun _ => q) (fun _ => q_ne_zero_2) _ J (x ^ a) D (x ^ (-A))


def existence_of_solution_for_all_fields (c₁ c : ℕ) : Prop :=
  ∀ (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (β : L ≃ₐ[ℚ] L) (sc : sieve_parameter_context) (g : Parameters), w.scaled_approximation_condition_field_sieve_construction c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], decreasing_truncated_sequence_prop sc.n a → g.consistent_weighting a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.approximation_structure_field_sieve_construction sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def galois_sieve_existence_property (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (c₁ c : ℕ) : Prop :=
  ∀ (β : L ≃ₐ[ℚ] L) (sc : sieve_parameter_context) (g : Parameters), w.scaled_approximation_condition_field_sieve_construction c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], decreasing_truncated_sequence_prop sc.n a → g.consistent_weighting a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.approximation_structure_field_sieve_construction sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

theorem exists_exponent_for_field (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) (c₁ : ℕ) : ∃ c, existence_of_solution_for_all_fields L c₁ c := hH c₁

variable {L}

structure prime_ideal_sieve_data (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (B : ℝ) (nat_matrix_to_real : ℕ) (ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B) (Z : ℝ)
    (cp : ext_group_action_structure w.toExt) (p : place_type_measure_minkowski_constructions L) (S : dense_embedding_data w.tomasking_structure cp p) where
  lower_bound_on_M : 5 ≤ (p.1.P : ℕ)
  pow_le : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ Z
  dual_pair_condition_orthogonal_partial_sums_bilinear_forms : L ≃ₐ[ℚ] L
  frob : ∀ a : 𝓞 L, p.1.ι (dual_pair_condition_orthogonal_partial_sums_bilinear_forms • a) = p.1.ι a ^ (p.1.P : ℕ)
  g : Parameters
  beta_T_bounds : w.full_approximation_property_field_sieve_construction nat_matrix_to_real sc g
  beta_times_t_le_b_2 : g.β * sc.T ≤ B
  lower_monotone_in_level : (g.K : ℝ) ≤ Z
  exp_neg_keta_le_three_pow : Real.exp (g.K * g.η) ≤ Z
  N₁ : ℕ
  m₁ : ℕ
  alg_closure_zmod_p_unitary_approximation_setup : ℕ
  h_n1_lower_bound : 2 ≤ N₁
  m_one_ge_one : 1 ≤ m₁
  m1_le_closure : m₁ ≤ alg_closure_zmod_p_unitary_approximation_setup
  eta_lower_bound : (N₁ : ℝ) * g.η ≤ 1 / 50
  eta_decay_rate : (N₁ : ℝ) * m₁ * g.η = Real.log (p.1.P : ℕ)
  frame_K_transformation : g.K = N₁ * alg_closure_zmod_p_unitary_approximation_setup
  υ : ℕ
  sc_lo_sq_bound : sc.lo ^ 2 ≤ ((p.1.P : ℕ) : ℝ) ^ υ
  h_pow_le_mul_lo_sq : ((p.1.P : ℕ) : ℝ) ^ υ ≤ (p.1.P : ℕ) * sc.lo ^ 2
  γ : ℝ
  gamma_pos_x : 0 < γ
  indep : Indep S (pair_set_spectral_character_approximation ℛ g) (g.β * Z).toNNReal sc.T γ

def prime_ideal_sieve_data.prime_ideal_sieve_data_enriched {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {B : ℝ} {nat_matrix_to_real : ℕ} {ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B} {Z : ℝ}
    (lower_bound_z : 100 ≤ Z) (bound_le_S : w.supported_by_K_only ^ 10 ≤ Z) (z_le_sc_n : Z ≤ sc.n) (log_bound_sqrt : Real.log sc.lo ≤ Real.sqrt Z)
    (h_log_bound_2 : Real.log sc.Y ≤ Real.sqrt Z) {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L} {S : dense_embedding_data w.tomasking_structure cp p}
    (E : prime_ideal_sieve_data w sc B nat_matrix_to_real ℛ Z cp p S) : main_structure_spectral_character_approximation L where
  w := w
  sc := sc
  B := B
  nat_matrix_to_real := nat_matrix_to_real
  ℛ := ℛ
  Z := Z
  lower_bound_z := lower_bound_z
  bound_le_S := bound_le_S
  z_le_sc_n := z_le_sc_n
  log_bound_sqrt := log_bound_sqrt
  h_log_bound_2 := h_log_bound_2
  p := p
  lower_bound_on_M := E.lower_bound_on_M
  pow_le := E.pow_le
  dual_pair_condition_orthogonal_partial_sums_bilinear_forms := E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms
  frob := E.frob
  g := E.g
  beta_T_bounds := E.beta_T_bounds
  beta_times_t_le_b_2 := E.beta_times_t_le_b_2
  lower_monotone_in_level := E.lower_monotone_in_level
  exp_neg_keta_le_three_pow := E.exp_neg_keta_le_three_pow
  N₁ := E.N₁
  m₁ := E.m₁
  alg_closure_zmod_p_unitary_approximation_setup := E.alg_closure_zmod_p_unitary_approximation_setup
  h_n1_lower_bound := E.h_n1_lower_bound
  m_one_ge_one := E.m_one_ge_one
  m1_le_closure := E.m1_le_closure
  eta_lower_bound := E.eta_lower_bound
  eta_decay_rate := E.eta_decay_rate
  frame_K_transformation := E.frame_K_transformation
  υ := E.υ
  sc_lo_sq_bound := E.sc_lo_sq_bound
  h_pow_le_mul_lo_sq := E.h_pow_le_mul_lo_sq
  cp := cp
  S := S
  γ := E.γ
  gamma_pos_x := E.gamma_pos_x
  indep := E.indep


structure full_sieve_construction {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ) where
  I_pos : 1 ≤ tendsto_to_zero_transverse_tendsto.I
  bound_A_jR_ge_R : 12 ≤ A
  a_nonneg : 0 ≤ a
  h_beta_pos_2 : 0 < β₀
  h_beta_bound : β₀ ≤ 1 / 10
  q_le_k0 : Q ≤ K₀
  log_discriminant_height_bound_reduction_valuation_roth : |NumberField.discr L| ≤ K₀
  q_not_div_discr : ¬ (Q : ℤ) ∣ NumberField.discr L
  exists_good_approximation : galois_sieve_existence_property L tendsto_to_zero_transverse_tendsto.w 20 cH
  c_h_lower_bound : 1 ≤ cH
  ch_le_c : cH ≤ c
  power_bound_16 : (tendsto_to_zero_transverse_tendsto.x ^ (a + 12)) ^ (cH + 1) ≤ tendsto_to_zero_transverse_tendsto.sc.T
  prime_q : Q.Prime
  q_lower_bound_2 : 5 ≤ Q
  M₀ : ℕ
  h_m0_pos : 0 < M₀
  h_eta_bound_5 : tendsto_to_zero_transverse_tendsto.η * tendsto_to_zero_transverse_tendsto.x ^ (-7 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.η / M₀
  eta_bound_2 : tendsto_to_zero_transverse_tendsto.η / M₀ ≤ tendsto_to_zero_transverse_tendsto.η * tendsto_to_zero_transverse_tendsto.x ^ (-6 : ℝ)
  q₀ : ℕ
  q0_prime : q₀.Prime
  frob_density_one : arith_frob_density L 1 q₀ = 1
  analytic_closure_bound : tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * cH + 10 * (a + 8)) ≤ q₀
  q_le_two_x : (q₀ : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * cH + 10 * (a + 8))
  Z : ℝ
  z_upper_bound : (q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) ≤ Z
  Z_O_i_le_S : Z ≤ tendsto_to_zero_transverse_tendsto.x ^ (40 * Fintype.card (L ≃ₐ[ℚ] L) * ((a + 12) * cH + 11 * (a + 31)))
  lower_bound_z : 100 ≤ Z
  sc' : sieve_parameter_context
  B' : ℝ
  nat_matrix_to_real : ℕ
  ℛ : sieve_data_structure_spectral_character_approximation tendsto_to_zero_transverse_tendsto.w sc' nat_matrix_to_real B'
  t_eq_z_pow : sc'.T = Z ^ scalar_multiple_of_set_sequence
  n'_eq : sc'.n = ⌈Z⌉₊
  omega_eq_2 : sc'.ω = tendsto_to_zero_transverse_tendsto.sc.ω
  h_lo_eq : sc'.lo = tendsto_to_zero_transverse_tendsto.sc.lo
  Y'_eq : sc'.Y = tendsto_to_zero_transverse_tendsto.sc.Y
  bound_le_S : tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ^ 10 ≤ Z
  z_le_sc_n : Z ≤ sc'.n
  log_bound_sqrt : Real.log sc'.lo ≤ Real.sqrt Z
  h_log_bound_2 : Real.log sc'.Y ≤ Real.sqrt Z
  k0_lt_q0 : K₀ < q₀
  sieve_height_bound : Z ^ (10 * (scalar_multiple_of_set_sequence + cubic_degree_bound_bounded_height_framework) + 100) ≤ tendsto_to_zero_transverse_tendsto.h
  product_xy_le_T : sc'.T ^ 20 ≤ tendsto_to_zero_transverse_tendsto.sc.T
  nat_matrix_to_real_2 : 4 ≤ nat_matrix_to_real
  e'_eq : sc'.e = (sc'.T ^ nat_matrix_to_real)⁻¹
  linear_log_cubic_bound : tendsto_to_zero_transverse_tendsto.sc.e ≤ sc'.e / sc'.T ^ 2
  params_x : Parameters
  sieve_dim : ℕ
  eta_def_2 : params_x.η = tendsto_to_zero_transverse_tendsto.η / M₀
  beta_eq_exp_expr : params_x.β = tendsto_to_zero_transverse_tendsto.h * Real.exp (-(sieve_dim * (tendsto_to_zero_transverse_tendsto.η / M₀)))
  beta_bound_2 : tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x / (Real.exp 1 * (q₀ : ℝ) ^ 2) ≤ params_x.β
  beta_upper_bound : params_x.β ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x / (q₀ : ℝ) ^ 2
  full_approx_field_sieve : tendsto_to_zero_transverse_tendsto.w.full_approximation_property_field_sieve_construction nat_matrix_to_real sc' params_x
  beta_times_t_le_b : params_x.β * sc'.T ≤ B'
  sieve_k_eq : params_x.K = sieve_dim + M₀ * tendsto_to_zero_transverse_tendsto.K
  cp : ext_group_action_structure tendsto_to_zero_transverse_tendsto.w.toExt
  dense_embedding : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data tendsto_to_zero_transverse_tendsto.w.tomasking_structure cp p
  supp : Finset (place_type_measure_minkowski_constructions L)
  mem_supp : ∀ p : place_type_measure_minkowski_constructions L, p ∈ supp ↔ (K₀ < (p.1.P : ℕ) ∧ (p.1.P : ℕ) ≤ q₀ ^ 2) ∨ (p.1.P : ℕ) = Q
  β : ℝ
  β_eq : β = tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x / (q₀ : ℝ) ^ 3
  γ : ℝ
  pl : ∀ p ∈ supp, prime_ideal_sieve_data tendsto_to_zero_transverse_tendsto.w sc' B' nat_matrix_to_real ℛ Z cp p (dense_embedding p)
  beta_preserved : ∀ p hp, (pl p hp).g.β = β
  pl_gamma_eq : ∀ p hp, (pl p hp).γ = γ
  n_one_eq : ∀ p hp, (pl p hp).N₁ = ⌈tendsto_to_zero_transverse_tendsto.x ^ (2 * (a + 30))⌉₊
  m_one_def : ∀ p hp, (pl p hp).m₁ = ⌈Real.log (p.1.P : ℕ) * tendsto_to_zero_transverse_tendsto.x ^ (a + 30)⌉₊
  closure_under_ops_bound : ∀ p hp, tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x ≤ β * Real.exp ((((pl p hp).alg_closure_zmod_p_unitary_approximation_setup : ℝ) - (pl p hp).m₁) * (pl p hp).N₁ * (pl p hp).g.η)
  exp_bound_x : ∀ p hp, β * Real.exp ((((pl p hp).alg_closure_zmod_p_unitary_approximation_setup : ℝ) - 1 - (pl p hp).m₁) * (pl p hp).N₁ * (pl p hp).g.η) <
    tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x
  valid_encoding_conditional : ∀ p hp, (prime_ideal_sieve_data.prime_ideal_sieve_data_enriched lower_bound_z bound_le_S z_le_sc_n log_bound_sqrt h_log_bound_2 (pl p hp)).valid_encoding_structure_conditional_midpoint_protocol threshold_n
  combined_norm_upper_bound : average_gap dense_embedding supp ≤ Real.exp (Z ^ cubic_degree_bound_bounded_height_framework)
  r' : ℕ
  q_bound : (Q : ℝ) ^ r' * (q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 ≤ tendsto_to_zero_transverse_tendsto.q
  h_q_bound : tendsto_to_zero_transverse_tendsto.q < (Q : ℝ) ^ (r' + 1) * (q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3

namespace full_sieve_construction

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}
  (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework)

def depends_on (p : place_type_measure_minkowski_constructions L) (hp : p ∈ R.supp) : main_structure_spectral_character_approximation L :=
  prime_ideal_sieve_data.prime_ideal_sieve_data_enriched R.lower_bound_z R.bound_le_S R.z_le_sc_n R.log_bound_sqrt R.h_log_bound_2 (R.pl p hp)

def rescaled_eta : ℝ := tendsto_to_zero_transverse_tendsto.η / R.M₀

end full_sieve_construction

end spectral_character_approximation
