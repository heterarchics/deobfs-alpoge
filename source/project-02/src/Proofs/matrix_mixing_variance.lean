import Proofs.lattice_approximation_construction_2
import Proofs.schanuel_approximation_bounds

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open bounded_height_framework.schanuel_constants_2 (growth_parameters scale_param inv_sq scaled_lambda ratio_mod_p)

def pair_index_matrix_bounds : Prop := ∀ {K : Type} [Field K] [CharZero K] {M : finite_strict_complete_distance.{0} K} {k m' R : ℕ} (z : ℕ → M.F) {r : ℝ},
  0 < k → 0 < m' → (∀ s, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z s) R) → (∀ s, norm_from_origin (z s) = r) →
  ∃ (v : Fin k → ℕ) (E : matrix_step_filtration_foundations.matrix_step_function_data_structure M k), (∀ a, 1 ≤ v a ∧ v a ≤ k * m') ∧
    (∀ a, E.g a = matrix_map_int_to_ring K !![1, -(v a : ℤ); 0, 1]) ∧ (∀ a, E.z a = z (v a)) ∧ (∀ a, E.R a = R) ∧
    (𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • E.mk_step_function_data.ef (((s : ℕ) + 1 : ℕ), 1)) ^ 2) ≤
      r ^ 2 - norm_from_origin ((k : ℝ≥0)⁻¹ • E.mk_step_function_data.ef (0, 1)) ^ 2 + 4 * r ^ 2 / k

section Defs
variable [K : growth_parameters] {A : adelic_structure} (d : entropy_structure A) (n a : ℕ)
def scaled_variance_param (s : Sc) : ℝ≥0 := (8 * n * scale_param s ^ (2 * a)).toNNReal
def offset_param (s : Sc) : ℝ := inv_sq s + 2 / scaled_variance_param n a s
def modified_energy_functional (s : Sc) : ℝ := scale_param s ^ (2 * a + 2)
def mk_positive_real (s : Sc) : ℝ := scaled_lambda s ((4 * a + 4) * (n + 1) + 1)
def power_ring_hom (s : Sc) : ℝ := mk_positive_real n a s * s.lam / scale_param s
abbrev size (s : Sc) (i : ℕ) : ℕ := s.weight_function_sieve_bilinear_intersection_axioms n 10 (3 * n + 51 - i)
structure pos_def_separated_adjoint_bounded (s : Sc) : Prop where
  order : 1 ≤ n
  accuracy : 1 ≤ a
  exponent : (12 * a + 12) * (n + 1) + 9 ≤ K.al
  ok : growth_parameters.valid_encoding_structure_conditional_midpoint_protocol s
variable {n}
structure truncation_data {s : Sc} (𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n 10 s) where
  D : ∀ p, dense_data_structure (𝒮 p).W
  low : ∀ p, step_finite_decomposition (D p) (inv_sq s) s.s_eq_lam
  high : ∀ p, step_finite_decomposition (D p) (offset_param n a s) s.s_eq_lam
  link : ∀ p j, (𝒮 p).T.G j = ((low p).G j).up n
variable {a} {s : Sc} {𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n 10 s} (T : truncation_data a 𝒮)
structure galois_descent_data_galois_descent_heights (c : chain_of_boxes n (size n s)) (I : Finset pair_index_type_entropy_decomposition_determinant) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F) (R B ς e δ : ℝ) : Prop where
  rat : IsRat d u R B
  mem : ∀ i < n, c.name i ∈ I
  fix : ∀ p, stabilizer_of_fixed_point (coordinate_projection_probabilistic_independence_bounds I) (uo p)
  good : almost_every_def ς fun p => dist (A.fiber_map_x p.1 u) ((𝒮 p).map_2 (uo p)) ≤ e ∧ weighted_homogeneous_support_condition (T.low p) c I δ (uo p)
def level_k_approximation_exists (k j : ℕ) : Prop := ∃ y : ∀ p, modular_function_space (𝒮 p).W j, (∀ p, Eqv (y p)) ∧
  (almost_every_def (9 * modified_energy_functional a s ^ k * mk_positive_real n a s) fun p =>
    pairwise_approximate_independence (modified_energy_functional a s ^ k * √(scale_param s * mk_positive_real n a s) * s.lam) (fun E => s.s_eq_lam • (T.low p).G j E) (y p) ∧
    pairwise_approximate_independence (modified_energy_functional a s ^ k * √(scale_param s * mk_positive_real n a s) * s.lam) (y p) (fun E => s.s_eq_lam • digit_value (T.high p) (j - k) j E) ∧
    ∀ E, uniform_random_variable E → norm_from_origin (proj_onto_special_set (y p E)) ≤ 2 * (modified_energy_functional a s ^ k * mk_positive_real n a s * s.lam)) ∧
  ∀ V, parameter_size_constraints_complexity_degree_bounds s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 50 - k)) →
    ∃ u, IsRat d u (6 * modified_energy_functional a s ^ k * s.lam * scale_param s ^ 2) (3 * modified_energy_functional a s ^ k * s.lam ^ 255) ∧
      bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 (9 * modified_energy_functional a s ^ k * mk_positive_real n a s) (modified_energy_functional a s ^ k * mk_positive_real n a s * s.lam) u (fun p => (y p).up n) V
end Defs

def base_point_existence_lattice_approximation_construction_3 : Prop := ∀ [growth_parameters] {n a : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)], pos_def_separated_adjoint_bounded n a s →
  ∀ p : divisibility_constraints_full 10 s.J, height_data_structure_scheme_height_bounds p.1 n s.s_eq_lam (epsilon_bound_probabilistic_independence_bounds (offset_param n a s) s.s_eq_lam) (epsilon_bound_v2 (offset_param n a s) s.s_eq_lam) (scale_param s) s.J ∧
    probabilistic_independence_bounds.sieve_parameter_conditions p.1 (inv_sq s) s.s_eq_lam ∧ probabilistic_independence_bounds.sieve_parameter_conditions p.1 (offset_param n a s) s.s_eq_lam ∧ ((p.1 : ℕ) : ℝ) ^ n ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 1

def parameter_constraints_lattice_approximation_construction : Prop := ∀ [growth_parameters] {n a : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)], pos_def_separated_adjoint_bounded n a s →
  1 ≤ scaled_variance_param n a s ∧ 202 * (scaled_variance_param n a s : ℝ) ≤ modified_energy_functional a s ∧ scale_param s ^ 6 ≤ mk_positive_real n a s ^ 3 * s.lam ∧
    modified_energy_functional a s ^ (n + 1) * √(scale_param s * mk_positive_real n a s) = 1 ∧ n * (kernel_weight (offset_param n a s) - kernel_weight (inv_sq s)) ≤ scaled_lambda s a ^ 2 / 4 ∧
    n * kernel_weight (offset_param n a s) ≤ 1 ∧ (∀ k, 2 * (s.weight_function_sieve_bilinear_intersection_axioms n 10 k : ℝ) * s.J ^ 45 ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (k + 1)) ∧
    400 * n * Real.log (size n s 0) ≤ scale_param s ^ 2

def inductive_step_insertion : Prop := ∀ [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C]
  {𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n 10 s} (T : truncation_data a 𝒮) {c : chain_of_boxes n (size n s)} {I : Finset pair_index_type_entropy_decomposition_determinant} {u : A.M.F}
  {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}, d.good_curve_structure C → pos_def_separated_adjoint_bounded n a s → galois_descent_data_galois_descent_heights d T c I u uo R B ς e δ →
  R ≤ 2 * s.lam * scale_param s ^ 2 → B ≤ s.J → norm_from_origin u ≤ 3 / 2 * s.lam * scale_param s → c.name n ∉ I → ∀ i : Fin n,
  ∃ (Ψ : ℝ) (u' : A.M.F) (h_witness_20 : ∀ p, (𝒮 p).W.M.F),
    galois_descent_data_galois_descent_heights d T c (insert (c.name n) I) u' h_witness_20 (R + 4) (B + s.lam ^ 4) (ς + 2 * s.sc_inv_lam_pow_c 3) (e + 5) (δ + 2) ∧
    norm_from_origin u' ^ 2 ≤ norm_from_origin u ^ 2 - Ψ + 23 * s.lam * scale_param s ^ 2 ∧
    almost_every_def (ς + 2 * s.sc_inv_lam_pow_c 3) fun p => dist ((c.box i).g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5

def initial_approximation_exists : Prop := ∀ [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C]
  {𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n 10 s} (T : truncation_data a 𝒮), d.good_curve_structure C → pos_def_separated_adjoint_bounded n a s →
  ∃ (c : chain_of_boxes n (size n s)) (I : Finset pair_index_type_entropy_decomposition_determinant) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    galois_descent_data_galois_descent_heights d T c I u uo (2 * s.lam * scale_param s ^ 2) (s.lam ^ 5) (mk_positive_real n a s) (power_ring_hom n a s) (power_ring_hom n a s) ∧ c.name n ∉ I ∧
    almost_every_def (mk_positive_real n a s) fun p => ∀ i, dist ((c.box i).g p.1 • uo p) (uo p) ≤ 6 * power_ring_hom n a s

def modular_lifting_step : Prop := ∀ [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C]
  {𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n 10 s} {Δ : Type} {k j Q : ℕ} [NeZero Q] {Z : product_finite_type → Δ} {x : Δ → ZMod Q}
  {v : A.M.F} {R B ς e δ : ℝ} {b : ∀ p, (𝒮 p).W.M.F} {Y : ∀ p, modular_function_space (𝒮 p).W j}, d.good_curve_structure C → pos_def_separated_adjoint_bounded n a s →
  1 ≤ k → k ≤ 2 * n + 50 → j ≤ n → Q ≤ size n s 0 → IsRat d v R B → R ≤ s.lam ^ 2 → B ≤ s.J →
  (∀ p, derivation_setup Z x (b p) j (2 * s.weight_function_sieve_bilinear_intersection_axioms n 10 k) s.J) → (∀ p, is_equivariant_with_constraint Z x (b p) s.s_eq_lam (Y p)) →
  (almost_every_def ς fun p => dist (A.fiber_map_x p.1 v) ((𝒮 p).map_2 (b p)) ≤ e ∧ approx_condition_B Z x (b p) j (2 * s.weight_function_sieve_bilinear_intersection_axioms n 10 k) s.J δ) →
  (almost_every_def (ς + 3 * s.sc_inv_lam_pow_c 1) fun p => ∀ E, uniform_random_variable E → norm_from_origin (proj_onto_special_set (Y p E)) ≤ e + δ + 5) ∧
  ∀ V, parameter_size_constraints_complexity_degree_bounds s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 k) →
    ∃ u, IsRat d u (R + s.lam * scale_param s ^ 2 + 2) (B + s.lam ^ 138) ∧
      bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 (ς + 2 * s.sc_inv_lam_pow_c 1) (e + δ + 4) u (fun p => (Y p).up n) V

def box_combining_step : Prop := ∀ [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C]
  {𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n 10 s} {k j : ℕ} (B : Box (s.weight_function_sieve_bilinear_intersection_axioms n 10 k) (s.weight_function_sieve_bilinear_intersection_axioms n 10 1)) {θ : ℝ≥0}
  {v v' : A.M.F} {R D ς e : ℝ} {y y₄ : ∀ p, modular_function_space (𝒮 p).W (j + 1)} {y' : ∀ p, modular_function_space (𝒮 p).W j}, d.good_curve_structure C →
  pos_def_separated_adjoint_bounded n a s → 2 ≤ k → k ≤ 2 * n + 50 → j < n → θ ≤ 2 * s.lam → IsRat d v R D → IsRat d v' R D →
  3 * R ≤ s.lam ^ 2 → 3 * D ≤ s.J → 30 ≤ e → (∀ p, Eqv (y p) ∧ Eqv (y' p)) → (∀ p, equivalence_via_theta_combination θ (y p) (y' p) (y₄ p)) →
  bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 ς e v (fun p => (y p).up n) (zmod_to_int_lift B.X) → bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 ς e v' (fun p => (y' p).up n) (zmod_to_int_lift B.Y) →
  ∃ (u : A.M.F) (b : ∀ p, (𝒮 p).W.M.F), IsRat d u (6 * R + 4 * s.lam * scale_param s ^ 2) (6 * D + 2 * s.lam ^ 255) ∧
    (∀ p, stabilizer_of_fixed_point B.Box_g6_eval (b p)) ∧ almost_every_def (2 * ς + s.sc_inv_lam_pow_c 1) fun p => dist (A.fiber_map_x p.1 u) ((𝒮 p).map_2 (b p)) ≤ 7 * e ∧
      (∀ E E₂, uniform_random_variable (prod_mk_2 E E₂) → norm_from_origin (proj_onto_special_set (theta_weighted_combination θ (y p) (y' p) E E₂)) ≤ 19 * e) ∧
      ∀ E : product_finite_type → ZMod ((p.1 : ℕ) ^ n), uniform_random_variable E → probability_x (fun ω => E ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift B.Box_g6_eval) ω) ≤ s.J⁻¹ ^ 4 / 2 →
        dist (b p) ((y₄ p).up n E) ≤ 12 * e

def base_level_approximation : Prop := ∀ [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C]
  {𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n 10 s} (T : truncation_data a 𝒮), d.good_curve_structure C → pos_def_separated_adjoint_bounded n a s →
  ∀ j ≤ n, level_k_approximation_exists d T 0 j

def level_induction_step : Prop := ∀ [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C]
  {𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n 10 s} (T : truncation_data a 𝒮), d.good_curve_structure C → pos_def_separated_adjoint_bounded n a s →
  ∀ k j, k ≤ j → j < n → level_k_approximation_exists d T k (j + 1) → level_k_approximation_exists d T k j → level_k_approximation_exists d T (k + 1) (j + 1)

def diagonal_level_solution : Prop := ∀ [growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n a : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C]
  {𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n 10 s} (T : truncation_data a 𝒮), d.good_curve_structure C → pos_def_separated_adjoint_bounded n a s →
  ∀ j ≤ n, level_k_approximation_exists d T j j → ∀ V : product_finite_type → ℤ, parameter_size_constraints_complexity_degree_bounds s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (ex n j)) →
  ∃ y, IsRat d y (scale_param s + 1) (s.lam ^ 256) ∧ bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 (scaled_lambda s a) (scaled_lambda s a) y (fun p => (𝒮 p).T.G j) V

end bounded_height_framework.E.lattice_approximation_construction
