module
public import Proofs.equivalence_transfer_bounds
public import Proofs.sieve_approximation_error_3
public import Proofs.equidistribution_sieve_bound
import Proofs.free_lattice_independence
import Proofs.predicate_height_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure
namespace valuation_and_integral_element_tools
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

theorem power_inequality_exponent_scale_reduction_transfer {x T a : ℝ} {N : ℕ} (hN : N ≠ 0) (hx : 0 ≤ x) (hT : 1 ≤ T) (h_prod_ne_zero : x ^ N ≤ T)
    (ha : (N : ℝ)⁻¹ ≤ a) : x ≤ T ^ a :=
  calc x = (x ^ N) ^ ((N : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx hN).symm
    _ ≤ T ^ ((N : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hx N) h_prod_ne_zero (by positivity)
    _ ≤ T ^ a := Real.rpow_le_rpow_of_exponent_le hT ha

theorem sc_T_at_least_one (sc : sieve_parameter_context) : 1 ≤ sc.T := by linarith [sc.sc_T_lower_bound]

theorem T_root_le_T (sc : sieve_parameter_context) : sc.T ^ (1 / 200 : ℝ) ≤ sc.T :=
  calc sc.T ^ (1 / 200 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (sc_T_at_least_one sc) (by norm_num)
    _ = sc.T := Real.rpow_one _

theorem T_root_at_least_100 (hT : zmod_equidistribution_main.sieve_condition sc) : 100 ≤ sc.T ^ (1 / 200 : ℝ) := by
  refine power_inequality_exponent_scale_reduction_transfer (N := 200) (by norm_num) (by norm_num) (sc_T_at_least_one sc) ?_ (by norm_num)
  calc (100 : ℝ) ^ 200 = 10 ^ 400 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ ≤ sc.T := hT.1

def reduce_scale (sc : sieve_parameter_context) (hT : zmod_equidistribution_main.sieve_condition sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) : sieve_parameter_context where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ (1 / 200 : ℝ)
  e := sc.e
  τ := sc.τ
  G := sc.G ^ 31
  lo := sc.lo
  Y := sc.Y
  scaled_component_has := sc.scaled_component_has
  n_at_least_one := sc.n_at_least_one
  log_bound_34 := hT.2.1.trans (Real.rpow_le_rpow_of_exponent_le (sc_T_at_least_one sc) (by norm_num))
  sc_T_lower_bound := T_root_at_least_100 hT
  t_upper_bound := (T_root_le_T sc).trans (sc.t_upper_bound.trans (le_self_pow₀ (by linarith [sc.sc_T_lower_bound, sc.t_upper_bound]) (by norm_num)))
  chain_edge_lengths_positive := sc.chain_edge_lengths_positive
  linear_log_cubic_bound := sc.linear_log_cubic_bound.trans (one_div_le_one_div_of_le (by linarith [T_root_at_least_100 hT]) (T_root_le_T sc))
  tau_positive_2 := sc.tau_positive_2
  tau_le_bound_2 := sc.tau_le_bound_2.trans (pow_le_pow_left₀ (div_nonneg sc.chain_edge_lengths_positive.le (by linarith [sc.sc_T_lower_bound]))
    (div_le_div_of_nonneg_left sc.chain_edge_lengths_positive.le (by linarith [T_root_at_least_100 hT]) (T_root_le_T sc)) 4)
  scale_bound := hΛ

theorem lambda_bound_from_e {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹) (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) :
    (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ := by
  have valuation_subring_integral : 0 ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h_min_spec : 0 ≤ sc.G := by linarith [sc.sc_T_lower_bound, sc.t_upper_bound]
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := by linarith [sc.sc_T_lower_bound, sc.t_upper_bound]
  rw [he, div_inv_eq_mul]
  calc (sc.G ^ 31 * sc.T ^ ce) ^ 20 ≤ (sc.G ^ 31 * sc.G ^ ce) ^ 20 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg h_min_spec _) (pow_nonneg valuation_subring_integral _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ valuation_subring_integral sc.t_upper_bound ce) (pow_nonneg h_min_spec _)) 20
    _ = sc.G ^ (620 + 20 * ce) := by ring
    _ ≤ sc.G ^ (10000 + 20 * ce) := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega)
    _ ≤ sc.ω.Λ := hΛ

theorem reduced_scale_satisfies_hT (hT : zmod_equidistribution_main.sieve_condition sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {Z : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z)
    (hZT : Z ^ 1000000 ≤ sc.T) (h_sep : sc.n * Real.log sc.Y ≤ Z) : zmod_equidistribution_main.sieve_condition (reduce_scale sc hT hΛ) := by
  have analytic_approx := sc_T_at_least_one sc
  have valuation_subring_integral : 0 ≤ sc.T := by linarith
  refine ⟨?_, ?_, ?_⟩
  · show (10 : ℝ) ^ 5000 ≤ sc.T ^ (1 / 200 : ℝ)
    calc (10 : ℝ) ^ 5000 ≤ Z ^ 5000 := pow_le_pow_left₀ (by norm_num) (by linarith) 5000
      _ ≤ sc.T ^ (1 / 200 : ℝ) := power_inequality_exponent_scale_reduction_transfer (N := 200) (by norm_num) (by positivity) analytic_approx
          (by rw [← pow_mul]; exact hZT) (by norm_num)
  · show sc.n * Real.log sc.Y ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (1 / 1000 : ℝ)
    rw [← Real.rpow_mul valuation_subring_integral]
    exact h_sep.trans (power_inequality_exponent_scale_reduction_transfer (N := 1000000) (by norm_num) (by linarith) analytic_approx hZT (by norm_num))
  · show sc.e ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (-20 : ℝ)
    rw [← Real.rpow_mul valuation_subring_integral]
    exact hT.2.2.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))

theorem x_bounded_by_reduced_T_root (hT : zmod_equidistribution_main.sieve_condition sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {Z : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 0 ≤ Z)
    (hZT : Z ^ 1000000 ≤ sc.T) {x : ℝ} (hx : x ≤ Z) : x ≤ (reduce_scale sc hT hΛ).T ^ (1 / 1000 : ℝ) := by
  show x ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (1 / 1000 : ℝ)
  rw [← Real.rpow_mul (by linarith [sc.sc_T_lower_bound])]
  exact hx.trans (power_inequality_exponent_scale_reduction_transfer (N := 1000000) (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds (sc_T_at_least_one sc) hZT (by norm_num))

theorem negative_power_bound_reduced (hT : zmod_equidistribution_main.sieve_condition sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {o : ℝ}
    (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) : o ≤ (reduce_scale sc hT hΛ).T ^ (-(1 / 2 : ℝ)) := by
  show o ≤ (sc.T ^ (1 / 200 : ℝ)) ^ (-(1 / 2 : ℝ))
  rw [← Real.rpow_mul (by linarith [sc.sc_T_lower_bound])]
  convert ho using 2
  norm_num

theorem complexity_bound_reduced (hT : zmod_equidistribution_main.sieve_condition sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) :
    zmod_equidistribution_main.sieve_decay_power (reduce_scale sc hT hΛ) 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
  unfold zmod_equidistribution_main.sieve_decay_power
  show (sc.T ^ (1 / 200 : ℝ)) ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6))
  rw [← Real.rpow_mul (by linarith [sc.sc_T_lower_bound])]
  exact Real.rpow_le_rpow_of_exponent_le (sc_T_at_least_one sc) (by norm_num)

theorem G_power_bound_reduced (hT : zmod_equidistribution_main.sieve_condition sc) (hΛ : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) :
    sc.G ^ 5 ≤ (reduce_scale sc hT hΛ).G :=
  pow_le_pow_right₀ (by linarith [sc.sc_T_lower_bound, sc.t_upper_bound]) (by norm_num)

theorem GT_product_power_lambda (hT : zmod_equidistribution_main.sieve_condition sc) (h_mapped_matrix : (sc.G ^ 31 / sc.e) ^ 20 ≤ sc.ω.Λ) {ce : ℕ}
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) :
    ((reduce_scale sc hT h_mapped_matrix).G * (reduce_scale sc hT h_mapped_matrix).T) ^ 280 ≤ (reduce_scale sc hT h_mapped_matrix).ω.Λ := by
  show (sc.G ^ 31 * sc.T ^ (1 / 200 : ℝ)) ^ 280 ≤ sc.ω.Λ
  have h_min_spec : 0 ≤ sc.G := by linarith [sc.sc_T_lower_bound, sc.t_upper_bound]
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := by linarith [sc.sc_T_lower_bound, sc.t_upper_bound]
  calc (sc.G ^ 31 * sc.T ^ (1 / 200 : ℝ)) ^ 280 ≤ (sc.G ^ 31 * sc.G) ^ 280 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg h_min_spec _) (Real.rpow_nonneg (by linarith [sc.sc_T_lower_bound]) _))
          (mul_le_mul_of_nonneg_left ((T_root_le_T sc).trans sc.t_upper_bound) (pow_nonneg h_min_spec _)) 280
    _ = sc.G ^ 8960 := by ring
    _ ≤ sc.G ^ (10000 + 20 * ce) := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega)
    _ ≤ sc.ω.Λ := hΛ

theorem submodule_fst_comap (hT : zmod_equidistribution_main.sieve_condition sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (h_sep : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (h_tendsto_5 : τ' ≤ sc.τ) (h_derivation_in : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_l_bound : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : approximation_data_field_sieve_construction w (∀ α, ZMod (Q α))} {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {δ ε : ℝ} (hle : Le zmod_shift_add ξ y δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (h_xi_in_r : matrix_word_data.shift_invariance_bounds ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : matrix_word_data.shift_invariance_bounds y (sc.G ^ 5) (sc.G ^ 31) o)
    {core_prime_bound yp : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_in_subalgebra : ∀ P, Eqv (core_prime_bound P)) (h_y_witness : ∀ P, Eqv (yp P)) (hξ : approximation_condition_sieve_approximation sc τ' ξ core_prime_bound ε) (hy : approximation_condition_sieve_approximation sc τ' y yp ε) :
    sc.ω.weight_exception_sum_bound (2 * ε + zmod_equidistribution_main.sieve_decay_power sc 6) fun P => approx_pair_shift_probabilistic_independence_bounds_2 (δ + 4 * ε + 4 * o + zmod_equidistribution_main.sieve_decay_power sc 6) (core_prime_bound P) (yp P) := by
  have h_mapped_matrix := lambda_bound_from_e he hΛ
  have h_z_nonneg : 0 ≤ Z := by linarith
  have h_sum_bound_3 := complexity_bound_reduced hT h_mapped_matrix
  have hD := le_implies_zero_bound (sc := reduce_scale sc hT h_mapped_matrix) (reduced_scale_satisfies_hT hT h_mapped_matrix one_point_weighted_sum_probabilistic_independence_bounds hZT h_sep) hτ h_tendsto_5
    (x_bounded_by_reduced_T_root hT h_mapped_matrix h_z_nonneg hZT h_derivation_in) hq (fun α => x_bounded_by_reduced_T_root hT h_mapped_matrix h_z_nonneg hZT (hlq α)) hQ
    (fun α => x_bounded_by_reduced_T_root hT h_mapped_matrix h_z_nonneg hZT (h_l_bound α)) hle (negative_power_bound_reduced hT h_mapped_matrix ho)
    (matrix_word_data.predicate_monotone_upper_predicate_height_bounds h_xi_in_r (G_power_bound_reduced hT h_mapped_matrix) le_rfl le_rfl)
    (matrix_word_data.predicate_monotone_upper_predicate_height_bounds hyR (G_power_bound_reduced hT h_mapped_matrix) le_rfl le_rfl) h_in_subalgebra h_y_witness hξ hy
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω hD (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

theorem main_transfer_with_smoothing (hT : zmod_equidistribution_main.sieve_condition sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (h_sep : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (h_tendsto_5 : τ' ≤ sc.τ) (h_derivation_in : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_l_bound : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : approximation_data_field_sieve_construction w (∀ α, ZMod (Q α))} {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ Z)
    {δ ε : ℝ} (hle : Le zmod_shift_add ξ (approximation_data_field_sieve_construction.cycle_add (approximation_data_field_sieve_construction.iInf_mem_x fun _ : σ => approximation_data_field_sieve_construction.scaled_cycle θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (h_xi_in_r : matrix_word_data.shift_invariance_bounds ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : matrix_word_data.shift_invariance_bounds y (sc.G ^ 5) (sc.G ^ 31) o)
    {core_prime_bound yp : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_in_subalgebra : ∀ P, Eqv (core_prime_bound P)) (h_y_witness : ∀ P, Eqv (yp P)) (hξ : approximation_condition_sieve_approximation sc τ' ξ core_prime_bound ε) (hy : approximation_condition_sieve_approximation sc τ' y yp ε) :
    sc.ω.weight_exception_sum_bound (2 * ε + zmod_equidistribution_main.sieve_decay_power sc 6) fun P => approx_pair_shift_probabilistic_independence_bounds_2 (δ + 4 * ε + 4 * o + zmod_equidistribution_main.sieve_decay_power sc 6) (core_prime_bound P)
      (fun E => span_of_finset_pairwise Finset.univ (fun α => θ • kernel_quotient_path_construction (w.core P).W' fun o => E o α) ⊞₂ yp P E) := by
  have h_mapped_matrix := lambda_bound_from_e he hΛ
  have h_z_nonneg : 0 ≤ Z := by linarith
  have h_sum_bound_3 := complexity_bound_reduced hT h_mapped_matrix
  have hD := equivalence_transfer_with_scalar_shift (sc := reduce_scale sc hT h_mapped_matrix) (reduced_scale_satisfies_hT hT h_mapped_matrix one_point_weighted_sum_probabilistic_independence_bounds hZT h_sep) hτ h_tendsto_5
    (x_bounded_by_reduced_T_root hT h_mapped_matrix h_z_nonneg hZT h_derivation_in) hq (fun α => x_bounded_by_reduced_T_root hT h_mapped_matrix h_z_nonneg hZT (hlq α)) hQ
    (fun α => x_bounded_by_reduced_T_root hT h_mapped_matrix h_z_nonneg hZT (h_l_bound α)) θ (x_bounded_by_reduced_T_root hT h_mapped_matrix h_z_nonneg hZT hθ) hle (negative_power_bound_reduced hT h_mapped_matrix ho)
    (matrix_word_data.predicate_monotone_upper_predicate_height_bounds h_xi_in_r (G_power_bound_reduced hT h_mapped_matrix) le_rfl le_rfl)
    (matrix_word_data.predicate_monotone_upper_predicate_height_bounds hyR (G_power_bound_reduced hT h_mapped_matrix) le_rfl le_rfl) h_in_subalgebra h_y_witness hξ hy
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω hD (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

theorem up (hT : zmod_equidistribution_main.sieve_condition sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (h_sep : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (h_tendsto_5 : τ' ≤ sc.τ) (h_derivation_in : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_l_bound : ∀ α, Real.log (Q α) ≤ Z)
    {ξ : approximation_data_field_sieve_construction w (∀ α, ZMod (Q α))} {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {δ ε : ℝ} (hε : ε ≤ 1 / 10)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ))) (h_xi_in_r : matrix_word_data.shift_invariance_bounds ξ (sc.G ^ 5) (sc.G ^ 31) o)
    (hyR : matrix_word_data.shift_invariance_bounds y (sc.G ^ 5) (sc.G ^ 31) o)
    {core_prime_bound yp : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_in_subalgebra : ∀ P, Eqv (core_prime_bound P)) (h_y_witness : ∀ P, Eqv (yp P)) (hξ : approximation_condition_sieve_approximation sc τ' ξ core_prime_bound ε) (hy : approximation_condition_sieve_approximation sc τ' y yp ε)
    (hD : sc.ω.weight_exception_sum_bound (1 / 4) fun P => approx_pair_shift_probabilistic_independence_bounds_2 δ (core_prime_bound P) (yp P)) :
    Le zmod_shift_add ξ y (δ + 4 * ε + 4 * o + zmod_equidistribution_main.sieve_decay_power sc 6) := by
  have h_mapped_matrix := lambda_bound_from_e he hΛ
  have h_z_nonneg : 0 ≤ Z := by linarith
  have h_sum_bound_3 := complexity_bound_reduced hT h_mapped_matrix
  have hU := sieve_leq_distance_bound (sc := reduce_scale sc hT h_mapped_matrix) (reduced_scale_satisfies_hT hT h_mapped_matrix one_point_weighted_sum_probabilistic_independence_bounds hZT h_sep) hτ h_tendsto_5
    (x_bounded_by_reduced_T_root hT h_mapped_matrix h_z_nonneg hZT h_derivation_in) hq (fun α => x_bounded_by_reduced_T_root hT h_mapped_matrix h_z_nonneg hZT (hlq α)) hQ
    (fun α => x_bounded_by_reduced_T_root hT h_mapped_matrix h_z_nonneg hZT (h_l_bound α)) hε (negative_power_bound_reduced hT h_mapped_matrix ho)
    (matrix_word_data.predicate_monotone_upper_predicate_height_bounds h_xi_in_r (G_power_bound_reduced hT h_mapped_matrix) le_rfl le_rfl)
    (matrix_word_data.predicate_monotone_upper_predicate_height_bounds hyR (G_power_bound_reduced hT h_mapped_matrix) le_rfl le_rfl) h_in_subalgebra h_y_witness hξ hy hD
  exact matrix_word_data.le_monotone_in_delta hU (by linarith)

theorem sieve_prime_extension_bound (hT : zmod_equidistribution_main.sieve_condition sc) {ce : ℕ} (he : sc.e = (sc.T ^ ce)⁻¹)
    (hΛ : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ) {Z : ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (hZT : Z ^ 1000000 ≤ sc.T)
    (h_sep : sc.n * Real.log sc.Y ≤ Z) {τ' : ℝ} (hτ : 0 < τ') (h_tendsto_5 : τ' ≤ sc.τ) (h_derivation_in : (Fintype.card σ : ℝ) ≤ Z)
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ Z)
    {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {ε o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 400 : ℝ)))
    (hyR : matrix_word_data.shift_invariance_bounds y (sc.G ^ 5) (sc.G ^ 31) o)
    {yp : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} (h_y_witness : ∀ P, Eqv (yp P))
    (hy : approximation_condition_sieve_approximation sc τ' y yp ε) :
    sc.ω.weight_exception_sum_bound (ε + zmod_equidistribution_main.sieve_decay_power sc 6) fun P =>
      ∀ E : product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E → norm_from_origin (proj_onto_set (yp P E)) ≤ ε + 4 * o + zmod_equidistribution_main.sieve_decay_power sc 6 := by
  have h_mapped_matrix := lambda_bound_from_e he hΛ
  have h_z_nonneg : 0 ≤ Z := by linarith
  have h_sum_bound_3 := complexity_bound_reduced hT h_mapped_matrix
  have hN := equidistribution_bound_sieve_approximation (sc := reduce_scale sc hT h_mapped_matrix) (reduced_scale_satisfies_hT hT h_mapped_matrix one_point_weighted_sum_probabilistic_independence_bounds hZT h_sep)
    (GT_product_power_lambda hT h_mapped_matrix hΛ) hτ h_tendsto_5
    (x_bounded_by_reduced_T_root hT h_mapped_matrix h_z_nonneg hZT h_derivation_in) hq (fun α => x_bounded_by_reduced_T_root hT h_mapped_matrix h_z_nonneg hZT (hlq α)) (negative_power_bound_reduced hT h_mapped_matrix ho)
    (matrix_word_data.predicate_monotone_upper_predicate_height_bounds hyR (G_power_bound_reduced hT h_mapped_matrix) le_rfl le_rfl) h_y_witness hy
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω hN (by linarith) fun P _ hP E hE => ?_
  exact (hP E hE).trans (by linarith)

end valuation_and_integral_element_tools
end spectral_character_approximation.normalization_structure
