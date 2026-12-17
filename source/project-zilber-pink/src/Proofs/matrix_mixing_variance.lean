import Proofs.lattice_approximation_construction_2
import Proofs.schanuel_approximation_bounds

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open bounded_height_framework.schanuel_constants_2 (OpSubgroupStructure trace_norm_weight inv_sq scaled_lambda sc_bound_coefficient)

def pair_index_matrix_bounds : Prop := ∀ {K : Type} [Field K] [CharZero K] {M : finite_strict_complete_distance.{0} K} {k m' R : ℕ} (z : ℕ → M.F) {r : ℝ},
  0 < k → 0 < m' → (∀ s, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z s) R) → (∀ s, p_adic_norm_formula (z s) = r) →
  ∃ (v : Fin k → ℕ) (E : matrix_step_filtration_foundations.matrix_step_function_data_structure M k), (∀ a, 1 ≤ v a ∧ v a ≤ k * m') ∧
    (∀ a, E.g a = matrix_map_int_to_ring K !![1, -(v a : ℤ); 0, 1]) ∧ (∀ a, E.z a = z (v a)) ∧ (∀ a, E.R a = R) ∧
    (𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • E.prime_power_vanishing.box_sum_over_finite_set (((s : ℕ) + 1 : ℕ), 1)) ^ 2) ≤
      r ^ 2 - p_adic_norm_formula ((k : ℝ≥0)⁻¹ • E.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 + 4 * r ^ 2 / k

section Defs
variable [K : OpSubgroupStructure] {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (n a : ℕ)
def scaled_variance_param (s : Sc) : ℝ≥0 := (8 * n * trace_norm_weight s ^ (2 * a)).toNNReal
def offset_param (s : Sc) : ℝ := inv_sq s + 2 / scaled_variance_param n a s
def power_param (s : Sc) : ℝ := trace_norm_weight s ^ (2 * a + 2)
def unit_sum_mod_p (s : Sc) : ℝ := scaled_lambda s ((4 * a + 4) * (n + 1) + 1)
def delta_i (s : Sc) : ℝ := unit_sum_mod_p n a s * s.lam / trace_norm_weight s
abbrev size (s : Sc) (i : ℕ) : ℕ := s.weight_function_sieve_bilinear_intersection_axioms n 10 (3 * n + 51 - i)
structure valid_params_structure (s : Sc) : Prop where
  order : 1 ≤ n
  accuracy : 1 ≤ a
  exponent : (12 * a + 12) * (n + 1) + 9 ≤ K.al
  ok : OpSubgroupStructure.base_change_data s
variable {n}
structure truncation_data {s : Sc} (𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n 10 s) where
  D : ∀ p, dense_data_structure (𝒮 p).W
  low : ∀ p, iterative_sequence_structure (D p) (inv_sq s) s.lam_eq
  high : ∀ p, iterative_sequence_structure (D p) (offset_param n a s) s.lam_eq
  link : ∀ p j, (𝒮 p).T.G j = ((low p).G j).up n
variable {a} {s : Sc} {𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n 10 s} (T : truncation_data a 𝒮)
structure galois_descent_data_galois_descent_heights (c : chain_of_boxes n (size n s)) (I : Finset pair_index_type_entropy_decomposition_determinant) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F) (R B ς e δ : ℝ) : Prop where
  rat : IsRat d u R B
  mem : ∀ i < n, c.name i ∈ I
  fix : ∀ p, stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) (uo p)
  good : weight_exception_sum_bound ς fun p => dist (A.field_map p.1 u) ((𝒮 p).core_morphism_map (uo p)) ≤ e ∧ weighted_homogeneous_support_condition (T.low p) c I δ (uo p)
def level_k_approximation_exists (k j : ℕ) : Prop := ∃ y : ∀ p, divisibility_structure (𝒮 p).W j, (∀ p, Eqv (y p)) ∧
  (weight_exception_sum_bound (9 * power_param a s ^ k * unit_sum_mod_p n a s) fun p =>
    approx_pair_shift_probabilistic_independence_bounds_2 (power_param a s ^ k * √(trace_norm_weight s * unit_sum_mod_p n a s) * s.lam) (fun E => s.lam_eq • (T.low p).G j E) (y p) ∧
    approx_pair_shift_probabilistic_independence_bounds_2 (power_param a s ^ k * √(trace_norm_weight s * unit_sum_mod_p n a s) * s.lam) (y p) (fun E => s.lam_eq • approximation_bound_with_error (T.high p) (j - k) j E) ∧
    ∀ E, proper_analytic_action_data E → p_adic_norm_formula (proj_onto_set (y p E)) ≤ 2 * (power_param a s ^ k * unit_sum_mod_p n a s * s.lam)) ∧
  ∀ V, parameter_size_constraints_complexity_degree_bounds s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 50 - k)) →
    ∃ u, IsRat d u (6 * power_param a s ^ k * s.lam * trace_norm_weight s ^ 2) (3 * power_param a s ^ k * s.lam ^ 255) ∧
      bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 (9 * power_param a s ^ k * unit_sum_mod_p n a s) (power_param a s ^ k * unit_sum_mod_p n a s * s.lam) u (fun p => (y p).up n) V
end Defs

def base_point_existence_lattice_approximation_construction_3 : Prop := ∀ [OpSubgroupStructure] {n a : ℕ} {s : Sc} [schanuel_constants_2.shift_le_out (n : ℝ)] [schanuel_constants_2.shift_le_out ((10 : ℕ) : ℝ)], valid_params_structure n a s →
  ∀ p : product_dimension_structure 10 s.J, good_parameters_structure_diophantine_approximation_parameters p.1 n s.lam_eq (epsilon_bound_probabilistic_independence_bounds (offset_param n a s) s.lam_eq) (epsilon_bound_v2 (offset_param n a s) s.lam_eq) (trace_norm_weight s) s.J ∧
    probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p.1 (inv_sq s) s.lam_eq ∧ probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p.1 (offset_param n a s) s.lam_eq ∧ ((p.1 : ℕ) : ℝ) ^ n ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 1

def parameter_constraints_lattice_approximation_construction : Prop := ∀ [OpSubgroupStructure] {n a : ℕ} {s : Sc} [schanuel_constants_2.shift_le_out (n : ℝ)] [schanuel_constants_2.shift_le_out ((10 : ℕ) : ℝ)], valid_params_structure n a s →
  1 ≤ scaled_variance_param n a s ∧ 202 * (scaled_variance_param n a s : ℝ) ≤ power_param a s ∧ trace_norm_weight s ^ 6 ≤ unit_sum_mod_p n a s ^ 3 * s.lam ∧
    power_param a s ^ (n + 1) * √(trace_norm_weight s * unit_sum_mod_p n a s) = 1 ∧ n * (log_ratio_expr (offset_param n a s) - log_ratio_expr (inv_sq s)) ≤ scaled_lambda s a ^ 2 / 4 ∧
    n * log_ratio_expr (offset_param n a s) ≤ 1 ∧ (∀ k, 2 * (s.weight_function_sieve_bilinear_intersection_axioms n 10 k : ℝ) * s.J ^ 45 ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (k + 1)) ∧
    400 * n * Real.log (size n s 0) ≤ trace_norm_weight s ^ 2

def inductive_step_insertion : Prop := ∀ [OpSubgroupStructure] {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.shift_le_out (n : ℝ)] [schanuel_constants_2.shift_le_out ((10 : ℕ) : ℝ)] [schanuel_constants_2.shift_le_out C]
  {𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n 10 s} (T : truncation_data a 𝒮) {c : chain_of_boxes n (size n s)} {I : Finset pair_index_type_entropy_decomposition_determinant} {u : A.M.F}
  {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}, d.good_curve_structure C → valid_params_structure n a s → galois_descent_data_galois_descent_heights d T c I u uo R B ς e δ →
  R ≤ 2 * s.lam * trace_norm_weight s ^ 2 → B ≤ s.J → p_adic_norm_formula u ≤ 3 / 2 * s.lam * trace_norm_weight s → c.name n ∉ I → ∀ i : Fin n,
  ∃ (Ψ : ℝ) (u' : A.M.F) (h_witness_11 : ∀ p, (𝒮 p).W.M.F),
    galois_descent_data_galois_descent_heights d T c (insert (c.name n) I) u' h_witness_11 (R + 4) (B + s.lam ^ 4) (ς + 2 * s.sc_inv_lam_pow_c 3) (e + 5) (δ + 2) ∧
    p_adic_norm_formula u' ^ 2 ≤ p_adic_norm_formula u ^ 2 - Ψ + 23 * s.lam * trace_norm_weight s ^ 2 ∧
    weight_exception_sum_bound (ς + 2 * s.sc_inv_lam_pow_c 3) fun p => dist ((c.box i).g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5

def initial_approximation_exists : Prop := ∀ [OpSubgroupStructure] {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.shift_le_out (n : ℝ)] [schanuel_constants_2.shift_le_out ((10 : ℕ) : ℝ)] [schanuel_constants_2.shift_le_out C]
  {𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n 10 s} (T : truncation_data a 𝒮), d.good_curve_structure C → valid_params_structure n a s →
  ∃ (c : chain_of_boxes n (size n s)) (I : Finset pair_index_type_entropy_decomposition_determinant) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    galois_descent_data_galois_descent_heights d T c I u uo (2 * s.lam * trace_norm_weight s ^ 2) (s.lam ^ 5) (unit_sum_mod_p n a s) (delta_i n a s) (delta_i n a s) ∧ c.name n ∉ I ∧
    weight_exception_sum_bound (unit_sum_mod_p n a s) fun p => ∀ i, dist ((c.box i).g p.1 • uo p) (uo p) ≤ 6 * delta_i n a s

def modular_lifting_step : Prop := ∀ [OpSubgroupStructure] {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.shift_le_out (n : ℝ)] [schanuel_constants_2.shift_le_out ((10 : ℕ) : ℝ)] [schanuel_constants_2.shift_le_out C]
  {𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n 10 s} {Δ : Type} {k j Q : ℕ} [NeZero Q] {Z : saturation_set → Δ} {x : Δ → ZMod Q}
  {v : A.M.F} {R B ς e δ : ℝ} {b : ∀ p, (𝒮 p).W.M.F} {Y : ∀ p, divisibility_structure (𝒮 p).W j}, d.good_curve_structure C → valid_params_structure n a s →
  1 ≤ k → k ≤ 2 * n + 50 → j ≤ n → Q ≤ size n s 0 → IsRat d v R B → R ≤ s.lam ^ 2 → B ≤ s.J →
  (∀ p, local_data_structure_lattice_approximation_construction Z x (b p) j (2 * s.weight_function_sieve_bilinear_intersection_axioms n 10 k) s.J) → (∀ p, is_equivariant_with_constraint Z x (b p) s.lam_eq (Y p)) →
  (weight_exception_sum_bound ς fun p => dist (A.field_map p.1 v) ((𝒮 p).core_morphism_map (b p)) ≤ e ∧ equivariant_projection Z x (b p) j (2 * s.weight_function_sieve_bilinear_intersection_axioms n 10 k) s.J δ) →
  (weight_exception_sum_bound (ς + 3 * s.sc_inv_lam_pow_c 1) fun p => ∀ E, proper_analytic_action_data E → p_adic_norm_formula (proj_onto_set (Y p E)) ≤ e + δ + 5) ∧
  ∀ V, parameter_size_constraints_complexity_degree_bounds s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 k) →
    ∃ u, IsRat d u (R + s.lam * trace_norm_weight s ^ 2 + 2) (B + s.lam ^ 138) ∧
      bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 (ς + 2 * s.sc_inv_lam_pow_c 1) (e + δ + 4) u (fun p => (Y p).up n) V

def box_combining_step : Prop := ∀ [OpSubgroupStructure] {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.shift_le_out (n : ℝ)] [schanuel_constants_2.shift_le_out ((10 : ℕ) : ℝ)] [schanuel_constants_2.shift_le_out C]
  {𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n 10 s} {k j : ℕ} (B : Box (s.weight_function_sieve_bilinear_intersection_axioms n 10 k) (s.weight_function_sieve_bilinear_intersection_axioms n 10 1)) {θ : ℝ≥0}
  {v v' : A.M.F} {R D ς e : ℝ} {y y₄ : ∀ p, divisibility_structure (𝒮 p).W (j + 1)} {y' : ∀ p, divisibility_structure (𝒮 p).W j}, d.good_curve_structure C →
  valid_params_structure n a s → 2 ≤ k → k ≤ 2 * n + 50 → j < n → θ ≤ 2 * s.lam → IsRat d v R D → IsRat d v' R D →
  3 * R ≤ s.lam ^ 2 → 3 * D ≤ s.J → 30 ≤ e → (∀ p, Eqv (y p) ∧ Eqv (y' p)) → (∀ p, equivalence_via_theta_combination θ (y p) (y' p) (y₄ p)) →
  bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς e v (fun p => (y p).up n) (inv_apply_2 B.X) → bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς e v' (fun p => (y' p).up n) (inv_apply_2 B.Y) →
  ∃ (u : A.M.F) (b : ∀ p, (𝒮 p).W.M.F), IsRat d u (6 * R + 4 * s.lam * trace_norm_weight s ^ 2) (6 * D + 2 * s.lam ^ 255) ∧
    (∀ p, stabilizer_of_coloring B.Box_g6_eval (b p)) ∧ weight_exception_sum_bound (2 * ς + s.sc_inv_lam_pow_c 1) fun p => dist (A.field_map p.1 u) ((𝒮 p).core_morphism_map (b p)) ≤ 7 * e ∧
      (∀ E E₂, proper_analytic_action_data (pair_height_add E E₂) → p_adic_norm_formula (proj_onto_set (theta_weighted_combination θ (y p) (y' p) E E₂)) ≤ 19 * e) ∧
      ∀ E : saturation_set → ZMod ((p.1 : ℕ) ^ n), proper_analytic_action_data E → probability_x (fun ω => E ω ≠ real_span_lie _ (inv_apply_2 B.Box_g6_eval) ω) ≤ s.J⁻¹ ^ 4 / 2 →
        dist (b p) ((y₄ p).up n E) ≤ 12 * e

def base_level_approximation : Prop := ∀ [OpSubgroupStructure] {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.shift_le_out (n : ℝ)] [schanuel_constants_2.shift_le_out ((10 : ℕ) : ℝ)] [schanuel_constants_2.shift_le_out C]
  {𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n 10 s} (T : truncation_data a 𝒮), d.good_curve_structure C → valid_params_structure n a s →
  ∀ j ≤ n, level_k_approximation_exists d T 0 j

def level_induction_step : Prop := ∀ [OpSubgroupStructure] {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.shift_le_out (n : ℝ)] [schanuel_constants_2.shift_le_out ((10 : ℕ) : ℝ)] [schanuel_constants_2.shift_le_out C]
  {𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n 10 s} (T : truncation_data a 𝒮), d.good_curve_structure C → valid_params_structure n a s →
  ∀ k j, k ≤ j → j < n → level_k_approximation_exists d T k (j + 1) → level_k_approximation_exists d T k j → level_k_approximation_exists d T (k + 1) (j + 1)

def diagonal_level_solution : Prop := ∀ [OpSubgroupStructure] {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.shift_le_out (n : ℝ)] [schanuel_constants_2.shift_le_out ((10 : ℕ) : ℝ)] [schanuel_constants_2.shift_le_out C]
  {𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n 10 s} (T : truncation_data a 𝒮), d.good_curve_structure C → valid_params_structure n a s →
  ∀ j ≤ n, level_k_approximation_exists d T j j → ∀ V : saturation_set → ℤ, parameter_size_constraints_complexity_degree_bounds s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (ex n j)) →
  ∃ y, IsRat d y (trace_norm_weight s + 1) (s.lam ^ 256) ∧ bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 (scaled_lambda s a) (scaled_lambda s a) y (fun p => (𝒮 p).T.G j) V

end bounded_height_framework.E.lattice_approximation_construction
