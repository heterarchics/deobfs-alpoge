import Proofs.weighted_potential_energy

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.compatible_shift_sequences
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure normed_smul_metric_space
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting)

def zero_sum_existence : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (k : ℕ) (E : bounded_matrix_family A k), E.exists_nonvanishing_homogeneous (0, 1) → ∀ s : Finset Nat.Primes,
  ∑ ℓ ∈ s, padic_matrix_height_bounds.prime_sum_coefficient E ℓ * Real.log ℓ ≤ product_formula_admissible d E

def main_rank_bound : Prop := ∀ (A : adelic_structure) (k : ℕ) (E : bounded_matrix_family A k) (s : ℤ) (j : ℕ), 2 ≤ k → E.exists_nonvanishing_homogeneous ((s : ℚ), 1) →
  E.atom_collection (j + 1) ≤ mapped_sub (matrix_step_filtration_foundations.left_J_negation !![1, -s; 0, 1] (j + 1))
    (matrix_step_filtration_foundations.singletons_iInf fun i : Fin (j + 1) => (E.ef ((s : ℚ), 1)).step ((E.is_real_vector : ℝ) - j - (i : ℕ) * k))

def ring_hom_commutes : Prop := ∀ (A : adelic_structure) (k : ℕ) (E : bounded_matrix_family A k) (ℓ : Nat.Primes) (s : ℤ) (j : ℕ), 2 ≤ k → s ≠ 0 → E.exists_nonvanishing_homogeneous ((s : ℚ), 1) →
  (A.d_minus ℓ (E.atom_collection (j + 1))).map (padic_matrix_height_bounds.ev 0 (j + 1)) ≤
    (A.pl ℓ).T.power_sum_product_bound (((E.is_real_vector : ℝ) - j) / k * padicValInt ℓ s)
      ((A.pl ℓ).step_function_map ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.ef ((s : ℚ), 1))).pt.1

def convexity_majorization_property : Prop := ∀ (A : adelic_structure) (ℓ : Nat.Primes) (y : A.M.F) (R : ℕ) (ξ : ℝ≥0), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R →
  (A.pl ℓ).T.bounded_height_number_field_conditions ((A.pl ℓ).step_function_map (ξ • y)).pt.1 (ξ * R) ∧
  (∀ a : ℤ, (A.pl ℓ).T.power_sum_product_bound (-((ξ : ℝ) * a)) (A.d_minus ℓ (y.step a)) ≤ ((A.pl ℓ).step_function_map (ξ • y)).pt.1) ∧
  ∀ G : (A.pl ℓ).T.Sub Unit, (A.pl ℓ).T.power_sum_product_bound (ξ * R) (A.pl ℓ).T.o ≤ G →
    (A.pl ℓ).T.rel ((A.pl ℓ).step_function_map (ξ • y)).pt.1 G ≤
      ∑ a ∈ Finset.Ioc (-(R : ℤ)) R, (A.pl ℓ).T.rel ((A.pl ℓ).T.power_sum_product_bound (-((ξ : ℝ) * a)) (A.d_minus ℓ (y.step a))) G

def small_height_null_vector : Prop := ∀ (A : adelic_structure) (_ : entropy_structure A) (k : ℕ) (E : bounded_matrix_family A k) (ℓ : Nat.Primes) (s : ℤ), 2 ≤ k → s ≠ 0 →
  E.exists_nonvanishing_homogeneous (0, 1) → E.exists_nonvanishing_homogeneous ((s : ℚ), 1) →
  dist ((A.pl ℓ).nonunit_iff_has_zero ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.ef (0, 1)))
    ((A.pl ℓ).nonunit_iff_has_zero ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.ef ((s : ℚ), 1))) ^ 2 ≤
    8 * ((padicValInt ℓ s : ℝ) * E.is_real_vector / k) * padic_matrix_height_bounds.prime_sum_coefficient E ℓ

def pigeonhole_height_bound_height_comparison_framework : Prop := ∀ (A : adelic_structure) (k : ℕ) (E : bounded_matrix_family A k) (ℓ : Nat.Primes) (s u : ℤ) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
  E.exists_nonvanishing_homogeneous (0, 1) → E.exists_nonvanishing_homogeneous ((s : ℚ), 1) →
  (A.pl ℓ).T.rel (A.d_minus ℓ ((E.ef (0, 1)).step ((E.is_real_vector : ℝ) - j)))
    ((A.pl ℓ).T.shift_join ((G : ℝ) * padicValInt ℓ u) (A.d_minus ℓ ((E.ef ((s : ℚ), 1)).step ((E.is_real_vector : ℝ) - j - G * k)))) ≤
    A.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (j + 1)) (E.atom_collection (j + 1))

def existence_of_good_step : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (k : ℕ) (E : bounded_matrix_family A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 →
  (u : ℤ) ∣ s → E.exists_nonvanishing_homogeneous (0, 1) → E.exists_nonvanishing_homogeneous ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
    L * relation_path_of_length.truncated_log_weighted_sum A u G ((E.ef (0, 1)).step a) ((E.ef ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ product_formula_admissible d E

def analytic_diophantine_approximation : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (q : Nat.Primes) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (n : A.X q),
  (∀ T, A.prime_eval_at_point q (act_on_subgroup A g T) (g • n) = A.prime_eval_at_point q T n) ∧ (∀ T, A.sub_module_closure_inductive T → local_height d q (g • n) (act_on_subgroup A g T) = local_height d q n T) ∧
  (∀ y, A.finite_step_range_condition y → dual_weighted_def d q (g • n) (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g y) = dual_weighted_def d q n y) ∧
  ∀ y z, A.mod_index q (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g y) (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g z) = A.mod_index q y z

def iterated_tower_bounds : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).atom_2 n = 0 → (A.pl q).atom_2 n' = 0 →
  (∀ T, |local_height d q n T - local_height d q n' T| ≤ Real.log q * dist n n') ∧
  (∀ y, |dual_weighted_def d q n y - dual_weighted_def d q n' y| ≤ Real.log q * (hermitian_norm y.shift_by_neg_mean * dist n n')) ∧
  (∀ S T : A.M.Sub Unit, |A.prime_eval_at_point q S n - A.prime_eval_at_point q T n| ≤ √(valued_lattice.discr_abs_ge_one S T) * dist n chain_of_boxes.o) ∧
  (∀ y, A.finite_step_range_condition y → -dual_weighted_def d q n y ≤ Real.log q * dist n chain_of_boxes.o * hermitian_norm y.shift_by_neg_mean) ∧
  ∀ y w : A.M.F, dual_weighted_def d q ((A.pl q).nonunit_iff_has_zero w) y ≤ d.D y - Real.log q * inner_product_def y.shift_by_neg_mean w.shift_by_neg_mean

def approximation_hypotheses_valuation_definitions : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (q : Nat.Primes) (n : A.X q), (A.pl q).atom_2 n = 0 →
  (∀ (T : A.M.Sub Unit) (c : ℝ≥0), dual_weighted_def d q n (c • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) = -(c * local_height d q n T)) ∧
  ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.triangle_and_distance_bounds C → 1 ≤ R → A.finite_step_range_condition y → A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R →
    dual_weighted_def d q n (y ⊞₂ z) ≤ dual_weighted_def d q n y + dual_weighted_def d q n z + C * R * Real.log (2 * R)

def diophantine_approximation_and_covering : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.sub_module_closure_inductive S → A.sub_module_closure_inductive T →
  0 ≤ prime_excluded_weighted_sum_group_action_invariance A q S T ∧ local_height d q n S + local_height d q n T + prime_excluded_weighted_sum_group_action_invariance A q S T ≤ local_height d q n (S ⊔ T) + local_height d q n (S ⊓ T) + 4

def polynomial_pairing : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ),
  (A.pl q).atom_2 n = 0 → A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → 0 < L →
  A.finite_step_range_condition (measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
  d.D (measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧ hermitian_norm (measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y).shift_by_neg_mean ≤ hermitian_norm y.shift_by_neg_mean ∧
  (∀ P, A.fiber_map_x P (measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y) = measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) (A.fiber_map_x P y)) ∧
  ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
    dual_weighted_def d q n (measure_minkowski_constructions.parameter_conditions.epsilon_index (a : ℝ) (L : ℝ≥0) y) - dual_weighted_def d q n y ≤ L * local_height d q n (y.step c)

def polynomial_nor_bound : Prop := ∀ (A : adelic_structure) (_ : entropy_structure A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
  (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → relation_path_of_length.truncated_log_weighted_sum A m φ U U' ≤ relation_path_of_length.truncated_log_weighted_sum A m φ' U U') ∧
  (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m →
    relation_path_of_length.truncated_log_weighted_sum A m φ (U ⊔ U') V ≤ relation_path_of_length.truncated_log_weighted_sum A m φ U V + relation_path_of_length.truncated_log_weighted_sum A m φ U' V + prime_excluded_weighted_sum_group_action_invariance A q U U' ∧
    relation_path_of_length.truncated_log_weighted_sum A m φ V (U ⊓ U') ≤ relation_path_of_length.truncated_log_weighted_sum A m φ V U + relation_path_of_length.truncated_log_weighted_sum A m φ V U' + prime_excluded_weighted_sum_group_action_invariance A q U U') ∧
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
    Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
    ∑ f, (Real.log (m f) * φ f * valued_lattice.rel U U' - relation_path_of_length.truncated_log_weighted_sum A (m f) (φ f) U U') ≤ prime_excluded_weighted_sum_group_action_invariance A q U U'

def basis_existence_decomposition : Prop := ∀ (L : Type) [Lattice L] (α : Type) (v : α → L) (ok : α → Prop) (f : L → ℝ) (j : L → L → ℝ) (e : ℝ) (N : ℕ),
  0 ≤ e → (∀ a, ok a → -e ≤ f (v a)) → (∀ x : galois_setting α, x.holds_free_lattice_evaluation ok → relation_path_of_length.tree_leaf_count_rational_projection_lattice_bounds x ≤ N → f (x.eval v) ≤ e) →
  (∀ x x' : galois_setting α, x.holds_free_lattice_evaluation ok → x'.holds_free_lattice_evaluation ok → 0 ≤ j (x.eval v) (x'.eval v) ∧
    f (x.eval v) + f (x'.eval v) + j (x.eval v) (x'.eval v) ≤ f (x.eval v ⊔ x'.eval v) + f (x.eval v ⊓ x'.eval v) + e) →
  (∀ x : galois_setting α, x.holds_free_lattice_evaluation ok → relation_path_of_length.tree_leaf_count_rational_projection_lattice_bounds x ≤ N → -f (x.eval v) ≤ (3 * relation_path_of_length.tree_leaf_count_rational_projection_lattice_bounds x - 2) * e) ∧
  ∀ x x' : galois_setting α, x.holds_free_lattice_evaluation ok → x'.holds_free_lattice_evaluation ok → relation_path_of_length.tree_leaf_count_rational_projection_lattice_bounds x + relation_path_of_length.tree_leaf_count_rational_projection_lattice_bounds x' ≤ N →
    j (x.eval v) (x'.eval v) ≤ 3 * (relation_path_of_length.tree_leaf_count_rational_projection_lattice_bounds x + relation_path_of_length.tree_leaf_count_rational_projection_lattice_bounds x') * e

end bounded_height_framework_2.E.compatible_shift_sequences
