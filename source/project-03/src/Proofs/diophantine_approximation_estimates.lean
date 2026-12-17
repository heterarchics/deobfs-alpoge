import Proofs.matrix_mixing_variance
import Proofs.dense_covering_construction
import Proofs.inductive_density_step
import Proofs.lattice_approx_construction_2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension (pair_index_to_nat approximation_step_frobenius_approximation_convergence)
open bounded_height_framework.schanuel_constants_2 (growth_parameters scale_param inv_sq scaled_lambda ratio_mod_p)
open bounded_height_framework.E.lattice_approximation_construction (lifted_structure_exists)

def exponent_bound_formula_main_result_estimates (n : ℕ) : ℕ := 84 * n + 94 + threshold_max_approximation_framework 2000 n

def main_approximation_hypothesis_main_result_estimates_2 : Prop := ∀ {A : adelic_structure} (d : entropy_structure A), d.good_curve_structure 2000 → ∀ (n : ℕ) (J t : ℝ), 0 < n →
  10 ^ 6 * ((threshold_max_approximation_framework 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (exponent_bound_formula_main_result_estimates n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
  schanuel_constants_2.house_bound_automorphism d (fun p _ _ _ 𝒥 => module_map_teichmuller.approximation_bound_property_module_map_teichmuller (p := p) 𝒥) n 10 2 (exponent_bound_formula_main_result_estimates n) (exponent_bound_formula_main_result_estimates n * 530) J t

def exists_dyadic_partition (t : ℝ) : ℕ := ⌈t ^ 7⌉₊
def per_vertex_budget {k : ℕ} (v : Fin k) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 1 / 2
def total_sum_of_squares (t : ℝ) : ℝ≥0 := 2 + exists_dyadic_partition t / 2
def gap_product (η l : ℝ) : ℝ := lo η l * (hi_embedding η l - lo η l)
def scaled_root_parameter (η l : ℝ) (j : ℕ) : ℝ := lo η l * √((2 * j + 1) * eval_option_pl_u η)
def error_bound_expression_main_result_estimates_2 (t η l ν e r : ℝ) : ℝ := gap_product η l / (ν - 1) + 4 * e + exists_dyadic_partition t * e ^ 2 / ν + r * (exists_dyadic_partition t + 2)
def inverse_fifth_root (t : ℝ) : ℝ := t⁻¹ ^ 5 / √t

structure parameter_constraints_main_result_estimates (p n : ℕ) (t η l : ℝ) : Prop where
  par : probabilistic_independence_bounds.sieve_parameter_conditions p η l
  width : η = t⁻¹ ^ 2
  sigma_tendsto_at_top : 10 ^ 6 ≤ t
  order : (n : ℝ) ≤ t
  pow : t ^ 20 ≤ l

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p]

def good_family_condition_main_result_estimates (V : alg_closure_zmod_p_probabilistic_independence_bounds p) (t η l ν : ℝ) (q : ℤ → V.M.F) : Prop := ∀ σ, norm_from_origin (q σ) = ν ∧ (q σ).step_mean = 0 ∧
  ∀ g, g = morphism_evaluation_at_points p (fun v : Fin ⌈l⌉₊ => ((v : ℕ) : ℤ) + 1) (fun v => q (((v : ℕ) : ℤ) + 1)) σ →
    (⌈l⌉₊ * ν) ^ 2 - 2 * ⌈l⌉₊ * gap_product η l ≤ norm_from_origin g ^ 2 ∧ dist g ((⌈l⌉₊ : ℝ≥0) • q σ) ≤ 3 * l / t

def span_single {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {l η : ℝ} (T : bounded_computable_fn W n l η) (j : ℕ) (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (σ : ℤ) : W.M.F :=
  approximation_step_frobenius_approximation_convergence T j 1 (span_scaled_element E₁ E₂ σ) E₂
end Prime

def midpoint_distance_bounds : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : alg_closure_zmod_p_probabilistic_independence_bounds p} (x y : V.M.F) (e c : ℝ), dist y x ≤ e →
  0 < c → c / 2 + e ≤ norm_from_origin x → norm_from_origin y / 2 - e ^ 2 / c ≤ norm_from_origin x - dist ((1 / 2 : ℝ≥0) • y) x

def main_existence_statement_main_result_estimates : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {t η l ν : ℝ} {q : ℤ → V.M.F},
  parameter_constraints_main_result_estimates p n t η l → 2 ≤ ν → good_family_condition_main_result_estimates V t η l ν q → ∃ (γ : ℤ → V.M.F) (μ : ℝ), ∀ σ, norm_from_origin (γ σ) = μ ∧
    dist (γ σ) (q σ) ≤ 3 / t ∧ ∀ a : Fin (exists_dyadic_partition t + 2) → V.M.F, (∀ v, (a v).step_mean = 0) →
      μ * (∑ v, (μ - dist (a v) (γ (pair_index_to_nat _ v))) - gap_product η l / (ν - 1)) ≤ inner_product_form (morphism_evaluation_at_points p (pair_index_to_nat _) a σ) (γ σ)

def sum_bound_statement : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {t η l ν r e r₀ : ℝ} {q : ℤ → V.M.F}
  (y a : Fin (exists_dyadic_partition t + 2) → V.M.F) (σ : ℤ), parameter_constraints_main_result_estimates p n t η l → 10 ≤ ν → good_family_condition_main_result_estimates V t η l ν q → e ≤ ν / 5 →
  (∀ v, norm_from_origin (y v) = r ∧ dist (y v) (q (pair_index_to_nat _ v)) ≤ e - 1 ∧ (a v).step_mean = 0 ∧ dist (a v) (per_vertex_budget v • y v) ≤ r₀) →
  ∑ v, norm_from_origin (a v) - norm_from_origin (morphism_evaluation_at_points p (pair_index_to_nat _) a σ) ≤ error_bound_expression_main_result_estimates_2 t η l ν e (2 * r₀)

def linear_map_distance_bound : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : alg_closure_zmod_p_probabilistic_independence_bounds p} {k : ℕ} (z : Fin (k + 2) → V.M.F) (r : ℝ)
  (σ : ℤ), k + 2 ≤ p → (∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → norm_from_origin (z v) ≤ r) → dist (morphism_evaluation_at_points p (pair_index_to_nat _) z σ) (z 0 ⊞₂ z 1) ≤ k * r

def good_family_preservation : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {weight_bracket_coefficients : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j : ℕ} {t η l : ℝ} (S : dense_embedding_data weight_bracket_coefficients n l η)
  {E₁ E₂ : product_finite_type → ZMod (p ^ n)}, parameter_constraints_main_result_estimates p n t η l → j < n → uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂) →
  good_family_condition_main_result_estimates S.W t η l (scaled_root_parameter η l j) (span_single S.T j E₁ E₂) ∧
    good_family_condition_main_result_estimates weight_bracket_coefficients t η l (scaled_root_parameter η l j) fun σ => S.map_2 (span_single S.T j E₁ E₂ σ)

def filtration_monotonicity : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {weight_bracket_coefficients : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j : ℕ} {η l : ℝ} (S : dense_embedding_data weight_bracket_coefficients n l η),
  probabilistic_independence_bounds.sieve_parameter_conditions p η l → lifted_structure_exists S → j < n → Le (S.T.G j) (S.T.G (j + 1)) ∧
    (eqv_and_measurable_structure fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) ∧
    Le (fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E

def norm_and_distance_identity : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {weight_bracket_coefficients : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j : ℕ} {η l : ℝ} (S : dense_embedding_data weight_bracket_coefficients n l η)
  {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (σ : ℤ), probabilistic_independence_bounds.sieve_parameter_conditions p η l → lifted_structure_exists S → j < n → uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂) →
  inner_product_form (span_single S.T j E₁ E₂ σ) (span_single S.T j E₁ E₂ 0 ⊞₂ span_single S.T j E₁ E₂ (-1)) = 2 * scaled_root_parameter η l j ^ 2 - lo η l ^ 2 * eval_option_pl_u η ∧
    dist (span_single S.T j E₁ E₂ 0 ⊞₂ span_single S.T j E₁ E₂ (-1)) ((2 : ℝ≥0) • span_single S.T j E₁ E₂ σ) ^ 2 = 2 * lo η l ^ 2 * eval_option_pl_u η

def approximation_error_bound_main_result_estimates : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {weight_bracket_coefficients : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j : ℕ} {t η l : ℝ} (S : dense_embedding_data weight_bracket_coefficients n l η)
  {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (σ : ℤ), parameter_constraints_main_result_estimates p n t η l → lifted_structure_exists S → j < n → uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂) →
  dist ((total_sum_of_squares t)⁻¹ • morphism_evaluation_at_points p (pair_index_to_nat (exists_dyadic_partition t + 2)) (fun v => per_vertex_budget v • span_single S.T j E₁ E₂ (pair_index_to_nat _ v)) σ)
    (span_single S.T j E₁ E₂ σ) ≤ 3 * lo η l * (inverse_fifth_root t + t⁻¹ ^ 8)

def parameter_inequality_chain_main_result_estimates_2 : Prop := ∀ {p n j : ℕ} {t η l ε : ℝ}, parameter_constraints_main_result_estimates p n t η l → j < n → 0 ≤ ε → ε ≤ 2 * t⁻¹ ^ 5 →
  10 ≤ scaled_root_parameter η l j ∧ lo η l * ε + 6 ≤ scaled_root_parameter η l j / 5 ∧
    (scaled_root_parameter η l j + lo η l * ε + 14) * error_bound_expression_main_result_estimates_2 t η l (scaled_root_parameter η l j) (lo η l * ε + 6) 9 ≤
      (1 + 3 / √t) * lo η l ^ 2 * eval_option_pl_u η

structure field_setup [K : growth_parameters] (n : ℕ) (s : Sc) : Prop where
  order : 1 ≤ n
  exponent : 20 ≤ K.al
  ok : growth_parameters.valid_encoding_structure_conditional_midpoint_protocol s

def parameter_satisfaction_main_result_estimates_2 : Prop := ∀ [growth_parameters] {n : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)], field_setup n s →
  ∀ p : divisibility_constraints_full 10 s.J, parameter_constraints_main_result_estimates p.1 n (scale_param s) (inv_sq s) s.lam

def finite_sum_two_plus_k_half : Prop := ∀ [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n j : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)]
  [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C] {𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : bounded_height_framework.schanuel_constants_2.mirror_pair_structure d 𝒮 j (exists_dyadic_partition (scale_param s) + 2) 1 ε₁ ε₂ D₁ D₂), d.good_curve_structure C → field_setup n s → j < n →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ (y z : Fin (exists_dyadic_partition (scale_param s) + 2) → A.M.F) (R : ℕ) (r : ℝ), (R : ℝ) ≤ s.lam ^ 2 ∧
    (∀ v, A.finite_step_range_condition (z v) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R ∧ |(z v).step_mean| ≤ 2 ∧ norm_from_origin (y v) = r ∧ dist (z v) (per_vertex_budget v • y v) ≤ 2 ∧
      dist (z v).shift_by_neg_mean (per_vertex_budget v • y v) ≤ 2) ∧
    ∑ v, d.D (z v) ≤ total_sum_of_squares (scale_param s) * (lo (inv_sq s) s.lam * (D₁ + D₂ + s.lam ^ 5)) ∧
    almost_every_def (ε₁ + ε₂ + s.sc_inv_lam_pow_c 1) fun p => ∀ v,
      dist (A.res_functorial_map p.1 (y v)) ((𝒮 p).map_2 (U.x p v)) ≤ lo (inv_sq s) s.lam * (ε₁ + ε₂) + 5

def reduction_bound : Prop := ∀ [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {s : Sc} [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C]
  {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) (hf : ∀ v, A.finite_step_range_condition (z v)) (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R), d.good_curve_structure C →
  growth_parameters.valid_encoding_structure_conditional_midpoint_protocol s → 1 ≤ Q → (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ 2 * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
  almost_every_def (2 * s.sc_inv_lam_pow_c 1) fun p : divisibility_constraints_full 10 s.J => ∀ x : Fin k → (A.res p.1).M.F,
    dist (A.res_functorial_map p.1 ((symmetry_extension.construct_matrix_family_sieve_approximation_bounds_2 z R hf hz).ef (int_pair_to_rat_pair (Q, 1))))
      (morphism_evaluation_at_points (K := AlgebraicClosure (ZMod p.1)) p.1 (pair_index_to_nat k) x Q) ≤ ∑ v, dist (A.res_functorial_map p.1 (z v)) (x v) + 1

def approx_rational_point_with_scaled_error : Prop := ∀ [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n j Q : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)]
  [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C] {𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : bounded_height_framework.schanuel_constants_2.mirror_pair_structure d 𝒮 j (exists_dyadic_partition (scale_param s) + 2) 1 ε₁ ε₂ D₁ D₂), d.good_curve_structure C → field_setup n s → j < n → 1 ≤ Q →
  Real.log Q ≤ 2 * s.J → ε₁ ≤ scaled_lambda s 5 → ε₂ ≤ scaled_lambda s 5 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ h,
    IsRat d h (s.lam ^ 4) (total_sum_of_squares (scale_param s) * lo (inv_sq s) s.lam * (D₁ + D₂ + ratio_mod_p s * Real.log Q + s.lam ^ 21)) ∧
    almost_every_def (ε₁ + ε₂ + 3 * s.sc_inv_lam_pow_c 1) fun p => dist (A.res_functorial_map p.1 h)
      ((𝒮 p).map_2 (morphism_evaluation_at_points p.1 (pair_index_to_nat _) (fun v => per_vertex_budget v • U.x p v) Q)) ≤ total_sum_of_squares (scale_param s) * (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 14)

def approx_rational_point_with_additive_error : Prop := ∀ [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n j Q : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)]
  [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C] {𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : bounded_height_framework.schanuel_constants_2.mirror_pair_structure d 𝒮 j (exists_dyadic_partition (scale_param s) + 2) 1 ε₁ ε₂ D₁ D₂), d.good_curve_structure C → field_setup n s →
  (∀ p, lifted_structure_exists (𝒮 p)) → j < n → 1 ≤ Q → Real.log Q ≤ 2 * s.J → ε₁ ≤ scaled_lambda s 5 → ε₂ ≤ scaled_lambda s 5 → D₁ ≤ s.J ^ 2 / 2 →
  D₂ ≤ s.J ^ 2 / 2 → ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + ratio_mod_p s * Real.log Q + s.lam ^ 21) ∧
    almost_every_def (ε₁ + ε₂ + 3 * s.sc_inv_lam_pow_c 1) fun p => dist (A.res_functorial_map p.1 w) ((𝒮 p).map_2
      ((𝒮 p).T.galois_module_structure_galois_lattice_decomposition j 1 (span_scaled_element (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p))) ≤ ε₁ + ε₂ + 7 / 2 * inverse_fifth_root (scale_param s)

def combine_fibre_approximations : Prop := ∀ [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n j : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)]
  [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C] (𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n 10 s) (z ε₁ ε₂ D₁ D₂ : ℝ), d.good_curve_structure C →
  field_setup n s → (∀ p, lifted_structure_exists (𝒮 p)) → j < n → 30 * s.sc_log_nat_ceil_bound n 10 ≤ z → z ≤ 2 * s.J → ε₁ ≤ scaled_lambda s 5 → ε₂ ≤ scaled_lambda s 5 →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
  bounded_height_framework.schanuel_constants_2.rat_approx_at_scale d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) (z / 2 + s.sc_log_nat_ceil_bound n 10) ε₁ D₁ →
  bounded_height_framework.schanuel_constants_2.rat_approx_at_scale d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (floor_exp_half z)) ε₂ D₂ →
  bounded_height_framework.schanuel_constants_2.rat_approx_at_scale d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (ε₁ + ε₂ + 4 * inverse_fifth_root (scale_param s))
    (D₁ + D₂ + ratio_mod_p s * Real.log (floor_exp_half z) + s.lam ^ 219)

def base_fibre_approximation : Prop := ∀ [K : growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)]
  [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C] (𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n 10 s), d.good_curve_structure C → lattice_approximation_construction.valid_params_structure n 6 s →
  (∀ p, lifted_structure_exists (𝒮 p)) → ∀ j ≤ n, ∀ z : ℝ, s.sc_log_nat_ceil_bound n 10 ≤ z → z ≤ 30 * s.sc_log_nat_ceil_bound n 10 →
  bounded_height_framework.schanuel_constants_2.rat_approx_at_scale d 𝒮 (fun p => (𝒮 p).T.G j) z (2 * scaled_lambda s 6) (s.lam ^ 256)

def inductive_fibre_approximation_main_result_estimates_2 : Prop := ∀ [K : growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)]
  [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C] (𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n 10 s), d.good_curve_structure C → lattice_approximation_construction.valid_params_structure n 6 s →
  (∀ p, lifted_structure_exists (𝒮 p)) → 5 * (2 * Real.log s.J + 4) ^ n ≤ √(scale_param s) → ∀ j ≤ n, ∀ z : ℝ, 10 * s.sc_log_nat_ceil_bound n 10 ≤ z →
  z ≤ 2 * s.J → bounded_height_framework.schanuel_constants_2.rat_approx_at_scale d 𝒮 (fun p => (𝒮 p).T.G j) z
    ((5 * (2 * Real.log s.J + 4) ^ j - 4) * inverse_fifth_root (scale_param s))
    (ratio_mod_p s * j * z + (2 * (2 * Real.log s.J + 4) ^ j - 1) * s.lam ^ 256)

def norm_metric_bounds : Prop := main_existence_statement_main_result_estimates → midpoint_distance_bounds → sum_bound_statement
def independent_pair_pythagorean_identities : Prop := filtration_monotonicity → norm_and_distance_identity
def metric_norm_inequalities : Prop := main_existence_statement_main_result_estimates → midpoint_distance_bounds → linear_map_distance_bound → good_family_preservation → norm_and_distance_identity → approximation_error_bound_main_result_estimates
def main_implication_four : Prop := parameter_satisfaction_main_result_estimates_2 → finite_sum_two_plus_k_half → reduction_bound → good_family_preservation → sum_bound_statement → parameter_inequality_chain_main_result_estimates_2 → approx_rational_point_with_scaled_error
def main_implication_five : Prop := parameter_satisfaction_main_result_estimates_2 → approx_rational_point_with_scaled_error → approximation_error_bound_main_result_estimates → approx_rational_point_with_additive_error
def main_implication_six : Prop := approx_rational_point_with_additive_error → combine_fibre_approximations
def main_implication_seven : Prop :=
  lattice_approximation_construction.base_point_existence_lattice_approximation_construction_3 → lattice_approximation_construction.base_level_approximation → lattice_approximation_construction.level_induction_step → lattice_approximation_construction.diagonal_level_solution → base_fibre_approximation
def main_implication_eight : Prop := base_fibre_approximation → combine_fibre_approximations → inductive_fibre_approximation_main_result_estimates_2
def power_sqrt_inequalities : Prop := inductive_fibre_approximation_main_result_estimates_2 → main_approximation_hypothesis_main_result_estimates_2

theorem base_point_existence_main (num : lattice_approximation_construction.base_point_existence_lattice_approximation_construction_3) (zero : lattice_approximation_construction.base_level_approximation) (succ : lattice_approximation_construction.level_induction_step)
    (small : lattice_approximation_construction.diagonal_level_solution) (pair_of_fin2 : midpoint_distance_bounds) (test : main_existence_statement_main_result_estimates) (two : linear_map_distance_bound) (lines : good_family_preservation)
    (cons : filtration_monotonicity) (h_intro_95 : parameter_inequality_chain_main_result_estimates_2) (lemma_nat_inequality : parameter_satisfaction_main_result_estimates_2) (pair_from_finset : finite_sum_two_plus_k_half) (red : reduction_bound)
    (difference_poly : norm_metric_bounds) (pairwise_basis_sum_hom : independent_pair_pythagorean_identities) (valuation_subring_triple_property : metric_norm_inequalities) (to_multilinear_map : main_implication_four) (fibre : main_implication_five)
    (extend_by_finite_type : main_implication_six) (least : main_implication_seven) (sizes : main_implication_eight) (top : power_sqrt_inequalities) : main_approximation_hypothesis_main_result_estimates_2 :=
  top (sizes (least num zero succ small) (extend_by_finite_type (fibre lemma_nat_inequality (to_multilinear_map lemma_nat_inequality pair_from_finset red lines (difference_poly test pair_of_fin2) h_intro_95)
    (valuation_subring_triple_property test pair_of_fin2 two lines (pairwise_basis_sum_hom cons)))))

end bounded_height_framework.E.main_result_estimates
