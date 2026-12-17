import Proofs.lattice_approximation_construction_2
import Proofs.schanuel_approximation_bounds

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open bounded_height_framework_2.schanuel_constants_2 (growth_parameters tower_monotonicity_hilbert_irreducibility_nullstellensatz inv_sq scaled_lambda ratio_mod_p)

def pair_index_matrix_bounds : Prop := ∀ {K : Type} [Field K] [CharZero K] {M : finite_strict_complete_distance.{0} K} {k m' R : ℕ} (z : ℕ → M.F) {r : ℝ},
  0 < k → 0 < m' → (∀ s, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z s) R) → (∀ s, hermitian_norm (z s) = r) →
  ∃ (v : Fin k → ℕ) (E : matrix_step_filtration_foundations.matrix_step_function_data_structure M k), (∀ a, 1 ≤ v a ∧ v a ≤ k * m') ∧
    (∀ a, E.g a = matrix_map_int_to_ring K !![1, -(v a : ℤ); 0, 1]) ∧ (∀ a, E.z a = z (v a)) ∧ (∀ a, E.R a = R) ∧
    (𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • E.horner_eval.ef (((s : ℕ) + 1 : ℕ), 1)) ^ 2) ≤
      r ^ 2 - hermitian_norm ((k : ℝ≥0)⁻¹ • E.horner_eval.ef (0, 1)) ^ 2 + 4 * r ^ 2 / k

section Defs
variable [K : growth_parameters] {A : adelic_structure} (d : entropy_structure A) (n a : ℕ)
def N_j_criterion (s : Sc) : ℝ≥0 := (8 * n * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ (2 * a)).toNNReal
def offset_param (s : Sc) : ℝ := inv_sq s + 2 / N_j_criterion n a s
def modified_energy_functional (s : Sc) : ℝ := tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ (2 * a + 2)
def sqrt_expression_nr (s : Sc) : ℝ := scaled_lambda s ((4 * a + 4) * (n + 1) + 1)
def moment_matrix (s : Sc) : ℝ := sqrt_expression_nr n a s * s.lam / tower_monotonicity_hilbert_irreducibility_nullstellensatz s
abbrev size (s : Sc) (i : ℕ) : ℕ := s.weight_function_sieve_bilinear_intersection_axioms n 10 (3 * n + 51 - i)
structure pos_def_separated_adjoint_bounded (s : Sc) : Prop where
  order : 1 ≤ n
  accuracy : 1 ≤ a
  exponent : (12 * a + 12) * (n + 1) + 9 ≤ K.al
  ok : growth_parameters.density_condition_good_points_density s
variable {n}
structure truncation_data {s : Sc} (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n 10 s) where
  D : ∀ p, dense_data_structure (𝒮 p).W
  low : ∀ p, step_finite_decomposition (D p) (inv_sq s) s.s_eq_lam
  high : ∀ p, step_finite_decomposition (D p) (offset_param n a s) s.s_eq_lam
  link : ∀ p j, (𝒮 p).T.G j = ((low p).G j).up n
variable {a} {s : Sc} {𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n 10 s} (T : truncation_data a 𝒮)
structure galois_descent_data_galois_descent_heights (c : chain_of_boxes n (size n s)) (I : Finset pair_index_type_entropy_decomposition_determinant) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F) (R B ς e δ : ℝ) : Prop where
  rat : IsRat d u R B
  mem : ∀ i < n, c.name i ∈ I
  fix : ∀ p, stabilizer_of_fixed_point (prime_homogeneity_conjecture I) (uo p)
  good : almost_every_def ς fun p => dist (A.fiber_map_x p.1 u) ((𝒮 p).map_2 (uo p)) ≤ e ∧ good_bound_structure_ackermann_iterate_bounds_3 (T.low p) c I δ (uo p)
def level_k_approximation_exists (k j : ℕ) : Prop := ∃ y : ∀ p, reduction_structure_residue_map_module_structure (𝒮 p).W j, (∀ p, Eqv (y p)) ∧
  (almost_every_def (9 * modified_energy_functional a s ^ k * sqrt_expression_nr n a s) fun p =>
    pairwise_approximate_independence (modified_energy_functional a s ^ k * √(tower_monotonicity_hilbert_irreducibility_nullstellensatz s * sqrt_expression_nr n a s) * s.lam) (fun E => s.s_eq_lam • (T.low p).G j E) (y p) ∧
    pairwise_approximate_independence (modified_energy_functional a s ^ k * √(tower_monotonicity_hilbert_irreducibility_nullstellensatz s * sqrt_expression_nr n a s) * s.lam) (y p) (fun E => s.s_eq_lam • digit_value (T.high p) (j - k) j E) ∧
    ∀ E, proper_analytic_action_data E → hermitian_norm (proj_onto_special_set (y p E)) ≤ 2 * (modified_energy_functional a s ^ k * sqrt_expression_nr n a s * s.lam)) ∧
  ∀ V, parameter_size_constraints_complexity_degree_bounds s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 50 - k)) →
    ∃ u, IsRat d u (6 * modified_energy_functional a s ^ k * s.lam * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2) (3 * modified_energy_functional a s ^ k * s.lam ^ 255) ∧
      bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 (9 * modified_energy_functional a s ^ k * sqrt_expression_nr n a s) (modified_energy_functional a s ^ k * sqrt_expression_nr n a s * s.lam) u (fun p => (y p).up n) V
end Defs

def base_point_existence_lattice_approximation_construction_3 : Prop := ∀ [growth_parameters] {n a : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)], pos_def_separated_adjoint_bounded n a s →
  ∀ p : divisibility_constraints_full 10 s.J, parameter_constraints_germ_weight_and_complexity_bounds p.1 n s.s_eq_lam (epsilon_bound_probabilistic_independence_bounds (offset_param n a s) s.s_eq_lam) (epsilon_bound_v2 (offset_param n a s) s.s_eq_lam) (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) s.J ∧
    probabilistic_independence_bounds.sieve_parameter_conditions p.1 (inv_sq s) s.s_eq_lam ∧ probabilistic_independence_bounds.sieve_parameter_conditions p.1 (offset_param n a s) s.s_eq_lam ∧ ((p.1 : ℕ) : ℝ) ^ n ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 1

def parameter_constraints_lattice_approximation_construction : Prop := ∀ [growth_parameters] {n a : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)], pos_def_separated_adjoint_bounded n a s →
  1 ≤ N_j_criterion n a s ∧ 202 * (N_j_criterion n a s : ℝ) ≤ modified_energy_functional a s ∧ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 6 ≤ sqrt_expression_nr n a s ^ 3 * s.lam ∧
    modified_energy_functional a s ^ (n + 1) * √(tower_monotonicity_hilbert_irreducibility_nullstellensatz s * sqrt_expression_nr n a s) = 1 ∧ n * (eval_option_pl_u (offset_param n a s) - eval_option_pl_u (inv_sq s)) ≤ scaled_lambda s a ^ 2 / 4 ∧
    n * eval_option_pl_u (offset_param n a s) ≤ 1 ∧ (∀ k, 2 * (s.weight_function_sieve_bilinear_intersection_axioms n 10 k : ℝ) * s.J ^ 45 ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (k + 1)) ∧
    400 * n * Real.log (size n s 0) ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2

def inductive_step_insertion : Prop := ∀ [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C]
  {𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n 10 s} (T : truncation_data a 𝒮) {c : chain_of_boxes n (size n s)} {I : Finset pair_index_type_entropy_decomposition_determinant} {u : A.M.F}
  {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}, d.good_curve_structure C → pos_def_separated_adjoint_bounded n a s → galois_descent_data_galois_descent_heights d T c I u uo R B ς e δ →
  R ≤ 2 * s.lam * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2 → B ≤ s.J → hermitian_norm u ≤ 3 / 2 * s.lam * tower_monotonicity_hilbert_irreducibility_nullstellensatz s → c.name n ∉ I → ∀ i : Fin n,
  ∃ (Ψ : ℝ) (u' : A.M.F) (h_witness_20 : ∀ p, (𝒮 p).W.M.F),
    galois_descent_data_galois_descent_heights d T c (insert (c.name n) I) u' h_witness_20 (R + 4) (B + s.lam ^ 4) (ς + 2 * s.sc_inv_lam_pow_c 3) (e + 5) (δ + 2) ∧
    hermitian_norm u' ^ 2 ≤ hermitian_norm u ^ 2 - Ψ + 23 * s.lam * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2 ∧
    almost_every_def (ς + 2 * s.sc_inv_lam_pow_c 3) fun p => dist ((c.box i).g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5

def initial_approximation_exists : Prop := ∀ [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C]
  {𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n 10 s} (T : truncation_data a 𝒮), d.good_curve_structure C → pos_def_separated_adjoint_bounded n a s →
  ∃ (c : chain_of_boxes n (size n s)) (I : Finset pair_index_type_entropy_decomposition_determinant) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    galois_descent_data_galois_descent_heights d T c I u uo (2 * s.lam * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2) (s.lam ^ 5) (sqrt_expression_nr n a s) (moment_matrix n a s) (moment_matrix n a s) ∧ c.name n ∉ I ∧
    almost_every_def (sqrt_expression_nr n a s) fun p => ∀ i, dist ((c.box i).g p.1 • uo p) (uo p) ≤ 6 * moment_matrix n a s

def modular_lifting_step : Prop := ∀ [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C]
  {𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n 10 s} {Δ : Type} {k j Q : ℕ} [NeZero Q] {Z : product_finite_type → Δ} {x : Δ → ZMod Q}
  {v : A.M.F} {R B ς e δ : ℝ} {b : ∀ p, (𝒮 p).W.M.F} {Y : ∀ p, reduction_structure_residue_map_module_structure (𝒮 p).W j}, d.good_curve_structure C → pos_def_separated_adjoint_bounded n a s →
  1 ≤ k → k ≤ 2 * n + 50 → j ≤ n → Q ≤ size n s 0 → IsRat d v R B → R ≤ s.lam ^ 2 → B ≤ s.J →
  (∀ p, local_data_structure_lattice_approximation_construction Z x (b p) j (2 * s.weight_function_sieve_bilinear_intersection_axioms n 10 k) s.J) → (∀ p, is_equivariant_with_constraint Z x (b p) s.s_eq_lam (Y p)) →
  (almost_every_def ς fun p => dist (A.fiber_map_x p.1 v) ((𝒮 p).map_2 (b p)) ≤ e ∧ equivariant_projection Z x (b p) j (2 * s.weight_function_sieve_bilinear_intersection_axioms n 10 k) s.J δ) →
  (almost_every_def (ς + 3 * s.sc_inv_lam_pow_c 1) fun p => ∀ E, proper_analytic_action_data E → hermitian_norm (proj_onto_special_set (Y p E)) ≤ e + δ + 5) ∧
  ∀ V, parameter_size_constraints_complexity_degree_bounds s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 k) →
    ∃ u, IsRat d u (R + s.lam * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2 + 2) (B + s.lam ^ 138) ∧
      bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 (ς + 2 * s.sc_inv_lam_pow_c 1) (e + δ + 4) u (fun p => (Y p).up n) V

def box_combining_step : Prop := ∀ [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C]
  {𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n 10 s} {k j : ℕ} (B : Box (s.weight_function_sieve_bilinear_intersection_axioms n 10 k) (s.weight_function_sieve_bilinear_intersection_axioms n 10 1)) {θ : ℝ≥0}
  {v v' : A.M.F} {R D ς e : ℝ} {y y₄ : ∀ p, reduction_structure_residue_map_module_structure (𝒮 p).W (j + 1)} {y' : ∀ p, reduction_structure_residue_map_module_structure (𝒮 p).W j}, d.good_curve_structure C →
  pos_def_separated_adjoint_bounded n a s → 2 ≤ k → k ≤ 2 * n + 50 → j < n → θ ≤ 2 * s.lam → IsRat d v R D → IsRat d v' R D →
  3 * R ≤ s.lam ^ 2 → 3 * D ≤ s.J → 30 ≤ e → (∀ p, Eqv (y p) ∧ Eqv (y' p)) → (∀ p, equivalence_via_theta_combination θ (y p) (y' p) (y₄ p)) →
  bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς e v (fun p => (y p).up n) (term_inv B.X) → bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς e v' (fun p => (y' p).up n) (term_inv B.Y) →
  ∃ (u : A.M.F) (b : ∀ p, (𝒮 p).W.M.F), IsRat d u (6 * R + 4 * s.lam * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2) (6 * D + 2 * s.lam ^ 255) ∧
    (∀ p, stabilizer_of_fixed_point B.Box_g6_eval (b p)) ∧ almost_every_def (2 * ς + s.sc_inv_lam_pow_c 1) fun p => dist (A.fiber_map_x p.1 u) ((𝒮 p).map_2 (b p)) ≤ 7 * e ∧
      (∀ E E₂, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E₂) → hermitian_norm (proj_onto_special_set (theta_weighted_combination θ (y p) (y' p) E E₂)) ≤ 19 * e) ∧
      ∀ E : product_finite_type → ZMod ((p.1 : ℕ) ^ n), proper_analytic_action_data E → probability_x (fun ω => E ω ≠ real_span_lie _ (term_inv B.Box_g6_eval) ω) ≤ s.J⁻¹ ^ 4 / 2 →
        dist (b p) ((y₄ p).up n E) ≤ 12 * e

def base_level_approximation : Prop := ∀ [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C]
  {𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n 10 s} (T : truncation_data a 𝒮), d.good_curve_structure C → pos_def_separated_adjoint_bounded n a s →
  ∀ j ≤ n, level_k_approximation_exists d T 0 j

def level_induction_step : Prop := ∀ [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C]
  {𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n 10 s} (T : truncation_data a 𝒮), d.good_curve_structure C → pos_def_separated_adjoint_bounded n a s →
  ∀ k j, k ≤ j → j < n → level_k_approximation_exists d T k (j + 1) → level_k_approximation_exists d T k j → level_k_approximation_exists d T (k + 1) (j + 1)

def diagonal_level_solution : Prop := ∀ [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C]
  {𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n 10 s} (T : truncation_data a 𝒮), d.good_curve_structure C → pos_def_separated_adjoint_bounded n a s →
  ∀ j ≤ n, level_k_approximation_exists d T j j → ∀ V : product_finite_type → ℤ, parameter_size_constraints_complexity_degree_bounds s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (ex n j)) →
  ∃ y, IsRat d y (tower_monotonicity_hilbert_irreducibility_nullstellensatz s + 1) (s.lam ^ 256) ∧ bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 (scaled_lambda s a) (scaled_lambda s a) y (fun p => (𝒮 p).T.G j) V

end bounded_height_framework_2.E.lattice_approximation_construction
