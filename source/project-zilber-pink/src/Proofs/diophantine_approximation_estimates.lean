import Proofs.matrix_mixing_variance
import Proofs.dense_covering_construction
import Proofs.inductive_density_step
import Proofs.lattice_approx_construction_2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension (negated_fin_embedding scaled_ker_projection)
open bounded_height_framework.schanuel_constants_2 (OpSubgroupStructure trace_norm_weight inv_sq scaled_lambda sc_bound_coefficient)
open bounded_height_framework.E.lattice_approximation_construction (lifted_structure_exists)

def exponent_bound_formula_main_result_estimates (n : ℕ) : ℕ := 84 * n + 94 + mem_sup_iff_sub_mul 2000 n

def main_approximation_hypothesis_main_result_estimates_2 : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A), d.good_curve_structure 2000 → ∀ (n : ℕ) (J t : ℝ), 0 < n →
  10 ^ 6 * ((mem_sup_iff_sub_mul 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (exponent_bound_formula_main_result_estimates n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
  schanuel_constants_2.house_bound_automorphism d (fun p _ _ _ 𝒥 => module_map_teichmuller.good_combinatorial_property (p := p) 𝒥) n 10 2 (exponent_bound_formula_main_result_estimates n) (exponent_bound_formula_main_result_estimates n * 530) J t

def ceiling_of_t_to_seventh (t : ℝ) : ℕ := ⌈t ^ 7⌉₊
def weight_nnratio {k : ℕ} (v : Fin k) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 1 / 2
def graph_inl_surjective (t : ℝ) : ℝ≥0 := 2 + ceiling_of_t_to_seventh t / 2
def gap_product (η l : ℝ) : ℝ := lo η l * (hi_expand η l - lo η l)
def scaled_root_parameter (η l : ℝ) (j : ℕ) : ℝ := lo η l * √((2 * j + 1) * log_ratio_expr η)
def error_bound_expression_main_result_estimates_2 (t η l ν e r : ℝ) : ℝ := gap_product η l / (ν - 1) + 4 * e + ceiling_of_t_to_seventh t * e ^ 2 / ν + r * (ceiling_of_t_to_seventh t + 2)
def inverse_fifth_root (t : ℝ) : ℝ := t⁻¹ ^ 5 / √t

structure parameter_constraints_main_result_estimates (p n : ℕ) (t η l : ℝ) : Prop where
  par : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l
  width : η = t⁻¹ ^ 2
  tower_one_lower_bound : 10 ^ 6 ≤ t
  order : (n : ℝ) ≤ t
  pow : t ^ 20 ≤ l

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p]

def good_family_condition_main_result_estimates (V : alg_closure_zmod_p_probabilistic_independence_bounds p) (t η l ν : ℝ) (q : ℤ → V.M.F) : Prop := ∀ σ, p_adic_norm_formula (q σ) = ν ∧ (q σ).step_mean = 0 ∧
  ∀ g, g = one_point_weighted_sum_probabilistic_independence_bounds p (fun v : Fin ⌈l⌉₊ => ((v : ℕ) : ℤ) + 1) (fun v => q (((v : ℕ) : ℤ) + 1)) σ →
    (⌈l⌉₊ * ν) ^ 2 - 2 * ⌈l⌉₊ * gap_product η l ≤ p_adic_norm_formula g ^ 2 ∧ dist g ((⌈l⌉₊ : ℝ≥0) • q σ) ≤ 3 * l / t

def row_update_single {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {l η : ℝ} (T : flat_sequence W n l η) (j : ℕ) (E₁ E₂ : saturation_set → ZMod (p ^ n)) (σ : ℤ) : W.M.F :=
  scaled_ker_projection T j 1 (height_inv_real_le_two E₁ E₂ σ) E₂
end Prime

def midpoint_distance_bounds : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : alg_closure_zmod_p_probabilistic_independence_bounds p} (x y : V.M.F) (e c : ℝ), dist y x ≤ e →
  0 < c → c / 2 + e ≤ p_adic_norm_formula x → p_adic_norm_formula y / 2 - e ^ 2 / c ≤ p_adic_norm_formula x - dist ((1 / 2 : ℝ≥0) • y) x

def height_approximation_data : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {t η l ν : ℝ} {q : ℤ → V.M.F},
  parameter_constraints_main_result_estimates p n t η l → 2 ≤ ν → good_family_condition_main_result_estimates V t η l ν q → ∃ (γ : ℤ → V.M.F) (μ : ℝ), ∀ σ, p_adic_norm_formula (γ σ) = μ ∧
    dist (γ σ) (q σ) ≤ 3 / t ∧ ∀ a : Fin (ceiling_of_t_to_seventh t + 2) → V.M.F, (∀ v, (a v).step_mean = 0) →
      μ * (∑ v, (μ - dist (a v) (γ (negated_fin_embedding _ v))) - gap_product η l / (ν - 1)) ≤ fin_sum_inclusion (one_point_weighted_sum_probabilistic_independence_bounds p (negated_fin_embedding _) a σ) (γ σ)

def sum_bound_statement : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {t η l ν r e r₀ : ℝ} {q : ℤ → V.M.F}
  (y a : Fin (ceiling_of_t_to_seventh t + 2) → V.M.F) (σ : ℤ), parameter_constraints_main_result_estimates p n t η l → 10 ≤ ν → good_family_condition_main_result_estimates V t η l ν q → e ≤ ν / 5 →
  (∀ v, p_adic_norm_formula (y v) = r ∧ dist (y v) (q (negated_fin_embedding _ v)) ≤ e - 1 ∧ (a v).step_mean = 0 ∧ dist (a v) (weight_nnratio v • y v) ≤ r₀) →
  ∑ v, p_adic_norm_formula (a v) - p_adic_norm_formula (one_point_weighted_sum_probabilistic_independence_bounds p (negated_fin_embedding _) a σ) ≤ error_bound_expression_main_result_estimates_2 t η l ν e (2 * r₀)

def linear_map_distance_bound : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : alg_closure_zmod_p_probabilistic_independence_bounds p} {k : ℕ} (z : Fin (k + 2) → V.M.F) (r : ℝ)
  (σ : ℤ), k + 2 ≤ p → (∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → p_adic_norm_formula (z v) ≤ r) → dist (one_point_weighted_sum_probabilistic_independence_bounds p (negated_fin_embedding _) z σ) (z 0 ⊞₂ z 1) ≤ k * r

def good_family_preservation : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {analytic_continuation_data : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j : ℕ} {t η l : ℝ} (S : dense_embedding_data analytic_continuation_data n l η)
  {E₁ E₂ : saturation_set → ZMod (p ^ n)}, parameter_constraints_main_result_estimates p n t η l → j < n → proper_analytic_action_data (pair_height_add E₁ E₂) →
  good_family_condition_main_result_estimates S.W t η l (scaled_root_parameter η l j) (row_update_single S.T j E₁ E₂) ∧
    good_family_condition_main_result_estimates analytic_continuation_data t η l (scaled_root_parameter η l j) fun σ => S.core_morphism_map (row_update_single S.T j E₁ E₂ σ)

def filtration_monotonicity : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {analytic_continuation_data : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j : ℕ} {η l : ℝ} (S : dense_embedding_data analytic_continuation_data n l η),
  probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l → lifted_structure_exists S → j < n → Le (S.T.G j) (S.T.G (j + 1)) ∧
    (eqv_and_measurable_structure fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) ∧
    Le (fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E

def norm_and_distance_identity : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {analytic_continuation_data : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j : ℕ} {η l : ℝ} (S : dense_embedding_data analytic_continuation_data n l η)
  {E₁ E₂ : saturation_set → ZMod (p ^ n)} (σ : ℤ), probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l → lifted_structure_exists S → j < n → proper_analytic_action_data (pair_height_add E₁ E₂) →
  fin_sum_inclusion (row_update_single S.T j E₁ E₂ σ) (row_update_single S.T j E₁ E₂ 0 ⊞₂ row_update_single S.T j E₁ E₂ (-1)) = 2 * scaled_root_parameter η l j ^ 2 - lo η l ^ 2 * log_ratio_expr η ∧
    dist (row_update_single S.T j E₁ E₂ 0 ⊞₂ row_update_single S.T j E₁ E₂ (-1)) ((2 : ℝ≥0) • row_update_single S.T j E₁ E₂ σ) ^ 2 = 2 * lo η l ^ 2 * log_ratio_expr η

def approximation_error_bound_main_result_estimates : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {analytic_continuation_data : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j : ℕ} {t η l : ℝ} (S : dense_embedding_data analytic_continuation_data n l η)
  {E₁ E₂ : saturation_set → ZMod (p ^ n)} (σ : ℤ), parameter_constraints_main_result_estimates p n t η l → lifted_structure_exists S → j < n → proper_analytic_action_data (pair_height_add E₁ E₂) →
  dist ((graph_inl_surjective t)⁻¹ • one_point_weighted_sum_probabilistic_independence_bounds p (negated_fin_embedding (ceiling_of_t_to_seventh t + 2)) (fun v => weight_nnratio v • row_update_single S.T j E₁ E₂ (negated_fin_embedding _ v)) σ)
    (row_update_single S.T j E₁ E₂ σ) ≤ 3 * lo η l * (inverse_fifth_root t + t⁻¹ ^ 8)

def parameter_inequality_chain_main_result_estimates_2 : Prop := ∀ {p n j : ℕ} {t η l ε : ℝ}, parameter_constraints_main_result_estimates p n t η l → j < n → 0 ≤ ε → ε ≤ 2 * t⁻¹ ^ 5 →
  10 ≤ scaled_root_parameter η l j ∧ lo η l * ε + 6 ≤ scaled_root_parameter η l j / 5 ∧
    (scaled_root_parameter η l j + lo η l * ε + 14) * error_bound_expression_main_result_estimates_2 t η l (scaled_root_parameter η l j) (lo η l * ε + 6) 9 ≤
      (1 + 3 / √t) * lo η l ^ 2 * log_ratio_expr η

structure field_setup [K : OpSubgroupStructure] (n : ℕ) (s : Sc) : Prop where
  order : 1 ≤ n
  exponent : 20 ≤ K.al
  ok : OpSubgroupStructure.base_change_data s

def parameter_satisfaction_main_result_estimates_2 : Prop := ∀ [OpSubgroupStructure] {n : ℕ} {s : Sc} [schanuel_constants_2.shift_le_out (n : ℝ)] [schanuel_constants_2.shift_le_out ((10 : ℕ) : ℝ)], field_setup n s →
  ∀ p : product_dimension_structure 10 s.J, parameter_constraints_main_result_estimates p.1 n (trace_norm_weight s) (inv_sq s) s.lam

def finite_sum_two_plus_k_half : Prop := ∀ [OpSubgroupStructure] {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n j : ℕ} {s : Sc} [schanuel_constants_2.shift_le_out (n : ℝ)]
  [schanuel_constants_2.shift_le_out ((10 : ℕ) : ℝ)] [schanuel_constants_2.shift_le_out C] {𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : bounded_height_framework.schanuel_constants_2.mirror_pair_structure d 𝒮 j (ceiling_of_t_to_seventh (trace_norm_weight s) + 2) 1 ε₁ ε₂ D₁ D₂), d.good_curve_structure C → field_setup n s → j < n →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ (y z : Fin (ceiling_of_t_to_seventh (trace_norm_weight s) + 2) → A.M.F) (R : ℕ) (r : ℝ), (R : ℝ) ≤ s.lam ^ 2 ∧
    (∀ v, A.finite_step_range_condition (z v) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R ∧ |(z v).step_mean| ≤ 2 ∧ p_adic_norm_formula (y v) = r ∧ dist (z v) (weight_nnratio v • y v) ≤ 2 ∧
      dist (z v).is_rat_of (weight_nnratio v • y v) ≤ 2) ∧
    ∑ v, d.D (z v) ≤ graph_inl_surjective (trace_norm_weight s) * (lo (inv_sq s) s.lam * (D₁ + D₂ + s.lam ^ 5)) ∧
    weight_exception_sum_bound (ε₁ + ε₂ + s.sc_inv_lam_pow_c 1) fun p => ∀ v,
      dist (A.field_map p.1 (y v)) ((𝒮 p).core_morphism_map (U.x p v)) ≤ lo (inv_sq s) s.lam * (ε₁ + ε₂) + 5

def reduction_bound : Prop := ∀ [OpSubgroupStructure] {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {s : Sc} [schanuel_constants_2.shift_le_out ((10 : ℕ) : ℝ)] [schanuel_constants_2.shift_le_out C]
  {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) (hf : ∀ v, A.finite_step_range_condition (z v)) (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R), d.good_curve_structure C →
  OpSubgroupStructure.base_change_data s → 1 ≤ Q → (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ 2 * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
  weight_exception_sum_bound (2 * s.sc_inv_lam_pow_c 1) fun p : product_dimension_structure 10 s.J => ∀ x : Fin k → (A.res p.1).M.F,
    dist (A.field_map p.1 ((symmetry_extension.mk_elstructure_from_family z R hf hz).box_sum_over_finite_set (imag_det_def (Q, 1))))
      (one_point_weighted_sum_probabilistic_independence_bounds (K := AlgebraicClosure (ZMod p.1)) p.1 (negated_fin_embedding k) x Q) ≤ ∑ v, dist (A.field_map p.1 (z v)) (x v) + 1

def approx_rational_point_with_scaled_error : Prop := ∀ [OpSubgroupStructure] {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n j Q : ℕ} {s : Sc} [schanuel_constants_2.shift_le_out (n : ℝ)]
  [schanuel_constants_2.shift_le_out ((10 : ℕ) : ℝ)] [schanuel_constants_2.shift_le_out C] {𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : bounded_height_framework.schanuel_constants_2.mirror_pair_structure d 𝒮 j (ceiling_of_t_to_seventh (trace_norm_weight s) + 2) 1 ε₁ ε₂ D₁ D₂), d.good_curve_structure C → field_setup n s → j < n → 1 ≤ Q →
  Real.log Q ≤ 2 * s.J → ε₁ ≤ scaled_lambda s 5 → ε₂ ≤ scaled_lambda s 5 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ h,
    IsRat d h (s.lam ^ 4) (graph_inl_surjective (trace_norm_weight s) * lo (inv_sq s) s.lam * (D₁ + D₂ + sc_bound_coefficient s * Real.log Q + s.lam ^ 21)) ∧
    weight_exception_sum_bound (ε₁ + ε₂ + 3 * s.sc_inv_lam_pow_c 1) fun p => dist (A.field_map p.1 h)
      ((𝒮 p).core_morphism_map (one_point_weighted_sum_probabilistic_independence_bounds p.1 (negated_fin_embedding _) (fun v => weight_nnratio v • U.x p v) Q)) ≤ graph_inl_surjective (trace_norm_weight s) * (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 14)

def approx_rational_point_with_additive_error : Prop := ∀ [OpSubgroupStructure] {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n j Q : ℕ} {s : Sc} [schanuel_constants_2.shift_le_out (n : ℝ)]
  [schanuel_constants_2.shift_le_out ((10 : ℕ) : ℝ)] [schanuel_constants_2.shift_le_out C] {𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : bounded_height_framework.schanuel_constants_2.mirror_pair_structure d 𝒮 j (ceiling_of_t_to_seventh (trace_norm_weight s) + 2) 1 ε₁ ε₂ D₁ D₂), d.good_curve_structure C → field_setup n s →
  (∀ p, lifted_structure_exists (𝒮 p)) → j < n → 1 ≤ Q → Real.log Q ≤ 2 * s.J → ε₁ ≤ scaled_lambda s 5 → ε₂ ≤ scaled_lambda s 5 → D₁ ≤ s.J ^ 2 / 2 →
  D₂ ≤ s.J ^ 2 / 2 → ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + sc_bound_coefficient s * Real.log Q + s.lam ^ 21) ∧
    weight_exception_sum_bound (ε₁ + ε₂ + 3 * s.sc_inv_lam_pow_c 1) fun p => dist (A.field_map p.1 w) ((𝒮 p).core_morphism_map
      ((𝒮 p).T.apply_martingale_transform j 1 (height_inv_real_le_two (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p))) ≤ ε₁ + ε₂ + 7 / 2 * inverse_fifth_root (trace_norm_weight s)

def combine_fibre_approximations : Prop := ∀ [OpSubgroupStructure] {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n j : ℕ} {s : Sc} [schanuel_constants_2.shift_le_out (n : ℝ)]
  [schanuel_constants_2.shift_le_out ((10 : ℕ) : ℝ)] [schanuel_constants_2.shift_le_out C] (𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n 10 s) (z ε₁ ε₂ D₁ D₂ : ℝ), d.good_curve_structure C →
  field_setup n s → (∀ p, lifted_structure_exists (𝒮 p)) → j < n → 30 * s.sc_log_nat_ceil_bound n 10 ≤ z → z ≤ 2 * s.J → ε₁ ≤ scaled_lambda s 5 → ε₂ ≤ scaled_lambda s 5 →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
  bounded_height_framework.schanuel_constants_2.rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) (z / 2 + s.sc_log_nat_ceil_bound n 10) ε₁ D₁ →
  bounded_height_framework.schanuel_constants_2.rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (floor_exp_half z)) ε₂ D₂ →
  bounded_height_framework.schanuel_constants_2.rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (ε₁ + ε₂ + 4 * inverse_fifth_root (trace_norm_weight s))
    (D₁ + D₂ + sc_bound_coefficient s * Real.log (floor_exp_half z) + s.lam ^ 219)

def base_fibre_approximation : Prop := ∀ [K : OpSubgroupStructure] {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n : ℕ} {s : Sc} [schanuel_constants_2.shift_le_out (n : ℝ)]
  [schanuel_constants_2.shift_le_out ((10 : ℕ) : ℝ)] [schanuel_constants_2.shift_le_out C] (𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n 10 s), d.good_curve_structure C → lattice_approximation_construction.valid_params_structure n 6 s →
  (∀ p, lifted_structure_exists (𝒮 p)) → ∀ j ≤ n, ∀ z : ℝ, s.sc_log_nat_ceil_bound n 10 ≤ z → z ≤ 30 * s.sc_log_nat_ceil_bound n 10 →
  bounded_height_framework.schanuel_constants_2.rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.G j) z (2 * scaled_lambda s 6) (s.lam ^ 256)

def inductive_fibre_approximation_main_result_estimates_2 : Prop := ∀ [K : OpSubgroupStructure] {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n : ℕ} {s : Sc} [schanuel_constants_2.shift_le_out (n : ℝ)]
  [schanuel_constants_2.shift_le_out ((10 : ℕ) : ℝ)] [schanuel_constants_2.shift_le_out C] (𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n 10 s), d.good_curve_structure C → lattice_approximation_construction.valid_params_structure n 6 s →
  (∀ p, lifted_structure_exists (𝒮 p)) → 5 * (2 * Real.log s.J + 4) ^ n ≤ √(trace_norm_weight s) → ∀ j ≤ n, ∀ z : ℝ, 10 * s.sc_log_nat_ceil_bound n 10 ≤ z →
  z ≤ 2 * s.J → bounded_height_framework.schanuel_constants_2.rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.G j) z
    ((5 * (2 * Real.log s.J + 4) ^ j - 4) * inverse_fifth_root (trace_norm_weight s))
    (sc_bound_coefficient s * j * z + (2 * (2 * Real.log s.J + 4) ^ j - 1) * s.lam ^ 256)

def norm_metric_bounds : Prop := height_approximation_data → midpoint_distance_bounds → sum_bound_statement
def independent_pair_pythagorean_identities : Prop := filtration_monotonicity → norm_and_distance_identity
def metric_norm_inequalities : Prop := height_approximation_data → midpoint_distance_bounds → linear_map_distance_bound → good_family_preservation → norm_and_distance_identity → approximation_error_bound_main_result_estimates
def main_implication_four : Prop := parameter_satisfaction_main_result_estimates_2 → finite_sum_two_plus_k_half → reduction_bound → good_family_preservation → sum_bound_statement → parameter_inequality_chain_main_result_estimates_2 → approx_rational_point_with_scaled_error
def main_implication_five : Prop := parameter_satisfaction_main_result_estimates_2 → approx_rational_point_with_scaled_error → approximation_error_bound_main_result_estimates → approx_rational_point_with_additive_error
def main_implication_six : Prop := approx_rational_point_with_additive_error → combine_fibre_approximations
def main_implication_seven : Prop :=
  lattice_approximation_construction.base_point_existence_lattice_approximation_construction_3 → lattice_approximation_construction.base_level_approximation → lattice_approximation_construction.level_induction_step → lattice_approximation_construction.diagonal_level_solution → base_fibre_approximation
def main_implication_eight : Prop := base_fibre_approximation → combine_fibre_approximations → inductive_fibre_approximation_main_result_estimates_2
def power_sqrt_inequalities : Prop := inductive_fibre_approximation_main_result_estimates_2 → main_approximation_hypothesis_main_result_estimates_2

theorem main_theorem_main_result_estimates (num : lattice_approximation_construction.base_point_existence_lattice_approximation_construction_3) (zero : lattice_approximation_construction.base_level_approximation) (succ : lattice_approximation_construction.level_induction_step)
    (small : lattice_approximation_construction.diagonal_level_solution) (unit_factor_two : midpoint_distance_bounds) (test : height_approximation_data) (two : linear_map_distance_bound) (lines : good_family_preservation)
    (cons : filtration_monotonicity) (h_intro_118 : parameter_inequality_chain_main_result_estimates_2) (jacobian_u_bound_exp : parameter_satisfaction_main_result_estimates_2) (select_by_onepoint : finite_sum_two_plus_k_half) (red : reduction_bound)
    (codimension_irreducible_component_dimension_3 : norm_metric_bounds) (pairwise_basis_sum_hom : independent_pair_pythagorean_identities) (valuation_subring_triple_property : metric_norm_inequalities) (base_structure_exists : main_implication_four) (fibre : main_implication_five)
    (bound_two_a : main_implication_six) (least : main_implication_seven) (sizes : main_implication_eight) : inductive_fibre_approximation_main_result_estimates_2 :=
  sizes (least num zero succ small) (bound_two_a (fibre jacobian_u_bound_exp (base_structure_exists jacobian_u_bound_exp select_by_onepoint red lines (codimension_irreducible_component_dimension_3 test unit_factor_two) h_intro_118)
    (valuation_subring_triple_property test unit_factor_two two lines (pairwise_basis_sum_hom cons))))

end bounded_height_framework.E.main_result_estimates
