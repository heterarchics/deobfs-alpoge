import Proofs.weighted_potential_energy

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 normed_smul_metric_space
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)

def zero_sum_existence : Prop := ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (k : ℕ) (E : bounded_matrix_family A k), E.bounded_prime_predicate (0, 1) → ∀ s : Finset Nat.Primes,
  ∑ ℓ ∈ s, padic_matrix_height_bounds.ratio_P_n_Nprime E ℓ * Real.log ℓ ≤ full_point d E

def main_rank_bound : Prop := ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (k : ℕ) (E : bounded_matrix_family A k) (s : ℤ) (j : ℕ), 2 ≤ k → E.bounded_prime_predicate ((s : ℚ), 1) →
  E.atom_collection (j + 1) ≤ g_S_bound (matrix_step_filtration_foundations.left_J_negation !![1, -s; 0, 1] (j + 1))
    (matrix_step_filtration_foundations.singletons_iInf fun i : Fin (j + 1) => (E.box_sum_over_finite_set ((s : ℚ), 1)).step ((E.is_real_vector : ℝ) - j - (i : ℕ) * k))

def ring_hom_commutes : Prop := ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (k : ℕ) (E : bounded_matrix_family A k) (ℓ : Nat.Primes) (s : ℤ) (j : ℕ), 2 ≤ k → s ≠ 0 → E.bounded_prime_predicate ((s : ℚ), 1) →
  (A.conjugate_tau ℓ (E.atom_collection (j + 1))).map (padic_matrix_height_bounds.ev 0 (j + 1)) ≤
    (A.pl ℓ).T.nat_poly_bound_growth_bound_predicates (((E.is_real_vector : ℝ) - j) / k * padicValInt ℓ s)
      ((A.pl ℓ).step_function_map ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.box_sum_over_finite_set ((s : ℚ), 1))).pt.1

def convexity_majorization_property : Prop := ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (ℓ : Nat.Primes) (y : A.M.F) (R : ℕ) (ξ : ℝ≥0), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R →
  (A.pl ℓ).T.main_estimates_and_descent ((A.pl ℓ).step_function_map (ξ • y)).pt.1 (ξ * R) ∧
  (∀ a : ℤ, (A.pl ℓ).T.nat_poly_bound_growth_bound_predicates (-((ξ : ℝ) * a)) (A.conjugate_tau ℓ (y.step a)) ≤ ((A.pl ℓ).step_function_map (ξ • y)).pt.1) ∧
  ∀ G : (A.pl ℓ).T.Sub Unit, (A.pl ℓ).T.nat_poly_bound_growth_bound_predicates (ξ * R) (A.pl ℓ).T.o ≤ G →
    (A.pl ℓ).T.rel ((A.pl ℓ).step_function_map (ξ • y)).pt.1 G ≤
      ∑ a ∈ Finset.Ioc (-(R : ℤ)) R, (A.pl ℓ).T.rel ((A.pl ℓ).T.nat_poly_bound_growth_bound_predicates (-((ξ : ℝ) * a)) (A.conjugate_tau ℓ (y.step a))) G

def m_def_11 : Prop := ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (_ : entropy_structure A) (k : ℕ) (E : bounded_matrix_family A k) (ℓ : Nat.Primes) (s : ℤ), 2 ≤ k → s ≠ 0 →
  E.bounded_prime_predicate (0, 1) → E.bounded_prime_predicate ((s : ℚ), 1) →
  dist ((A.pl ℓ).nonunit_iff_valuation_lt_one ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.box_sum_over_finite_set (0, 1)))
    ((A.pl ℓ).nonunit_iff_valuation_lt_one ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.box_sum_over_finite_set ((s : ℚ), 1))) ^ 2 ≤
    8 * ((padicValInt ℓ s : ℝ) * E.is_real_vector / k) * padic_matrix_height_bounds.ratio_P_n_Nprime E ℓ

def functor_preserves_fn : Prop := ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (k : ℕ) (E : bounded_matrix_family A k) (ℓ : Nat.Primes) (s u : ℤ) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
  E.bounded_prime_predicate (0, 1) → E.bounded_prime_predicate ((s : ℚ), 1) →
  (A.pl ℓ).T.rel (A.conjugate_tau ℓ ((E.box_sum_over_finite_set (0, 1)).step ((E.is_real_vector : ℝ) - j)))
    ((A.pl ℓ).T.holds_for_small_eta ((G : ℝ) * padicValInt ℓ u) (A.conjugate_tau ℓ ((E.box_sum_over_finite_set ((s : ℚ), 1)).step ((E.is_real_vector : ℝ) - j - G * k)))) ≤
    A.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (j + 1)) (E.atom_collection (j + 1))

def functor_preserves_tg : Prop := ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (k : ℕ) (E : bounded_matrix_family A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 →
  (u : ℤ) ∣ s → E.bounded_prime_predicate (0, 1) → E.bounded_prime_predicate ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
    L * relation_path_of_length.truncated_log_weighted_sum A u G ((E.box_sum_over_finite_set (0, 1)).step a) ((E.box_sum_over_finite_set ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ full_point d E

def analytic_diophantine_approximation : Prop := ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (q : Nat.Primes) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (n : A.X q),
  (∀ T, A.prime_eval_at_point q (act_on_subgroup A g T) (g • n) = A.prime_eval_at_point q T n) ∧ (∀ T, A.sub_module_closure_inductive T → epsilon_lift d q (g • n) (act_on_subgroup A g T) = epsilon_lift d q n T) ∧
  (∀ y, A.finite_step_range_condition y → dual_weighted_def d q (g • n) (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y) = dual_weighted_def d q n y) ∧
  ∀ y z, A.vec_single_of_vanishing q (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g y) (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g z) = A.vec_single_of_vanishing q y z

def iterated_tower_bounds : Prop := ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).atom_2 n = 0 → (A.pl q).atom_2 n' = 0 →
  (∀ T, |epsilon_lift d q n T - epsilon_lift d q n' T| ≤ Real.log q * dist n n') ∧
  (∀ y, |dual_weighted_def d q n y - dual_weighted_def d q n' y| ≤ Real.log q * (p_adic_norm_formula y.is_rat_of * dist n n')) ∧
  (∀ S T : A.M.Sub Unit, |A.prime_eval_at_point q S n - A.prime_eval_at_point q T n| ≤ √(valued_lattice.D1_lt_d S T) * dist n chain_of_boxes.o) ∧
  (∀ y, A.finite_step_range_condition y → -dual_weighted_def d q n y ≤ Real.log q * dist n chain_of_boxes.o * p_adic_norm_formula y.is_rat_of) ∧
  ∀ y w : A.M.F, dual_weighted_def d q ((A.pl q).nonunit_iff_valuation_lt_one w) y ≤ d.D y - Real.log q * fin_sum_inclusion y.is_rat_of w.is_rat_of

def irreducible_triple_structure : Prop := ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (q : Nat.Primes) (n : A.X q), (A.pl q).atom_2 n = 0 →
  (∀ (T : A.M.Sub Unit) (c : ℝ≥0), dual_weighted_def d q n (c • step_function_structure_entropy_decomposition_determinant.lift_equiv T) = -(c * epsilon_lift d q n T)) ∧
  ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.triangle_and_distance_bounds C → 1 ≤ R → A.finite_step_range_condition y → A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R →
    dual_weighted_def d q n (y ⊞₂ z) ≤ dual_weighted_def d q n y + dual_weighted_def d q n z + C * R * Real.log (2 * R)

def diophantine_approximation_and_covering : Prop := ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.sub_module_closure_inductive S → A.sub_module_closure_inductive T →
  0 ≤ prime_excluded_weighted_sum_group_action_invariance A q S T ∧ epsilon_lift d q n S + epsilon_lift d q n T + prime_excluded_weighted_sum_group_action_invariance A q S T ≤ epsilon_lift d q n (S ⊔ T) + epsilon_lift d q n (S ⊓ T) + 4

def polynomial_pairing : Prop := ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ),
  (A.pl q).atom_2 n = 0 → A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → 0 < L →
  A.finite_step_range_condition (measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
  d.D (measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧ p_adic_norm_formula (measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y).is_rat_of ≤ p_adic_norm_formula y.is_rat_of ∧
  (∀ P, A.field_map P (measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y) = measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) (A.field_map P y)) ∧
  ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
    dual_weighted_def d q n (measure_minkowski_constructions.parameter_conditions.def_complement_element (a : ℝ) (L : ℝ≥0) y) - dual_weighted_def d q n y ≤ L * epsilon_lift d q n (y.step c)

def polynomial_nor_bound : Prop := ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (_ : entropy_structure A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
  (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → relation_path_of_length.truncated_log_weighted_sum A m φ U U' ≤ relation_path_of_length.truncated_log_weighted_sum A m φ' U U') ∧
  (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m →
    relation_path_of_length.truncated_log_weighted_sum A m φ (U ⊔ U') V ≤ relation_path_of_length.truncated_log_weighted_sum A m φ U V + relation_path_of_length.truncated_log_weighted_sum A m φ U' V + prime_excluded_weighted_sum_group_action_invariance A q U U' ∧
    relation_path_of_length.truncated_log_weighted_sum A m φ V (U ⊓ U') ≤ relation_path_of_length.truncated_log_weighted_sum A m φ V U + relation_path_of_length.truncated_log_weighted_sum A m φ V U' + prime_excluded_weighted_sum_group_action_invariance A q U U') ∧
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
    Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
    ∑ f, (Real.log (m f) * φ f * valued_lattice.rel U U' - relation_path_of_length.truncated_log_weighted_sum A (m f) (φ f) U U') ≤ prime_excluded_weighted_sum_group_action_invariance A q U U'

def basis_existence_decomposition : Prop := ∀ (L : Type) [Lattice L] (α : Type) (v : α → L) (ok : α → Prop) (f : L → ℝ) (j : L → L → ℝ) (e : ℝ) (N : ℕ),
  0 ≤ e → (∀ a, ok a → -e ≤ f (v a)) → (∀ x : boolean_formula α, x.holds_free_lattice_evaluation ok → relation_path_of_length.tree_leaf_count_rational_projection_lattice_bounds x ≤ N → f (x.eval v) ≤ e) →
  (∀ x x' : boolean_formula α, x.holds_free_lattice_evaluation ok → x'.holds_free_lattice_evaluation ok → 0 ≤ j (x.eval v) (x'.eval v) ∧
    f (x.eval v) + f (x'.eval v) + j (x.eval v) (x'.eval v) ≤ f (x.eval v ⊔ x'.eval v) + f (x.eval v ⊓ x'.eval v) + e) →
  (∀ x : boolean_formula α, x.holds_free_lattice_evaluation ok → relation_path_of_length.tree_leaf_count_rational_projection_lattice_bounds x ≤ N → -f (x.eval v) ≤ (3 * relation_path_of_length.tree_leaf_count_rational_projection_lattice_bounds x - 2) * e) ∧
  ∀ x x' : boolean_formula α, x.holds_free_lattice_evaluation ok → x'.holds_free_lattice_evaluation ok → relation_path_of_length.tree_leaf_count_rational_projection_lattice_bounds x + relation_path_of_length.tree_leaf_count_rational_projection_lattice_bounds x' ≤ N →
    j (x.eval v) (x'.eval v) ≤ 3 * (relation_path_of_length.tree_leaf_count_rational_projection_lattice_bounds x + relation_path_of_length.tree_leaf_count_rational_projection_lattice_bounds x') * e

end bounded_height_framework.E.global_zeta_properties
