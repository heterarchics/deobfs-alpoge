import Proofs.weighted_potential_energy

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure normed_smul_metric_space
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)

def spectrum_map_composition : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (k : ℕ) (E : bounded_matrix_family A k), E.twisted_all_steps_in_complement (0, 1) → ∀ s : Finset Nat.Primes,
  ∑ ℓ ∈ s, padic_matrix_height_bounds.prime_sum_coefficient E ℓ * Real.log ℓ ≤ energy_sum_def d E

def galois_ring_of_integers : Prop := ∀ (A : adelic_structure) (k : ℕ) (E : bounded_matrix_family A k) (s : ℤ) (j : ℕ), 2 ≤ k → E.twisted_all_steps_in_complement ((s : ℚ), 1) →
  E.atom_collection (j + 1) ≤ mapped_sub (matrix_step_filtration_foundations.matrix_to_companion_matrix !![1, -s; 0, 1] (j + 1))
    (matrix_step_filtration_foundations.singletons_iInf fun i : Fin (j + 1) => (E.ef ((s : ℚ), 1)).step ((E.total_rank_sum : ℝ) - j - (i : ℕ) * k))

def ring_hom_commutes : Prop := ∀ (A : adelic_structure) (k : ℕ) (E : bounded_matrix_family A k) (ℓ : Nat.Primes) (s : ℤ) (j : ℕ), 2 ≤ k → s ≠ 0 → E.twisted_all_steps_in_complement ((s : ℚ), 1) →
  (A.map_stab ℓ (E.atom_collection (j + 1))).map (padic_matrix_height_bounds.ev 0 (j + 1)) ≤
    (A.pl ℓ).T.power_2 (((E.total_rank_sum : ℝ) - j) / k * padicValInt ℓ s)
      ((A.pl ℓ).step_function_map ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.ef ((s : ℚ), 1))).pt.1

def convexity_majorization_property : Prop := ∀ (A : adelic_structure) (ℓ : Nat.Primes) (y : A.M.F) (R : ℕ) (ξ : ℝ≥0), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R →
  (A.pl ℓ).T.bounded_height_number_field_structure ((A.pl ℓ).step_function_map (ξ • y)).pt.1 (ξ * R) ∧
  (∀ a : ℤ, (A.pl ℓ).T.power_2 (-((ξ : ℝ) * a)) (A.map_stab ℓ (y.step a)) ≤ ((A.pl ℓ).step_function_map (ξ • y)).pt.1) ∧
  ∀ G : (A.pl ℓ).T.Sub Unit, (A.pl ℓ).T.power_2 (ξ * R) (A.pl ℓ).T.o ≤ G →
    (A.pl ℓ).T.rel ((A.pl ℓ).step_function_map (ξ • y)).pt.1 G ≤
      ∑ a ∈ Finset.Ioc (-(R : ℤ)) R, (A.pl ℓ).T.rel ((A.pl ℓ).T.power_2 (-((ξ : ℝ) * a)) (A.map_stab ℓ (y.step a))) G

def distance_squared_bound_property : Prop := ∀ (A : adelic_structure) (_ : entropy_structure A) (k : ℕ) (E : bounded_matrix_family A k) (ℓ : Nat.Primes) (s : ℤ), 2 ≤ k → s ≠ 0 →
  E.twisted_all_steps_in_complement (0, 1) → E.twisted_all_steps_in_complement ((s : ℚ), 1) →
  dist ((A.pl ℓ).scale_selection ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.ef (0, 1)))
    ((A.pl ℓ).scale_selection ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.ef ((s : ℚ), 1))) ^ 2 ≤
    8 * ((padicValInt ℓ s : ℝ) * E.total_rank_sum / k) * padic_matrix_height_bounds.prime_sum_coefficient E ℓ

def denominator_clearing : Prop := ∀ (A : adelic_structure) (k : ℕ) (E : bounded_matrix_family A k) (ℓ : Nat.Primes) (s u : ℤ) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
  E.twisted_all_steps_in_complement (0, 1) → E.twisted_all_steps_in_complement ((s : ℚ), 1) →
  (A.pl ℓ).T.rel (A.map_stab ℓ ((E.ef (0, 1)).step ((E.total_rank_sum : ℝ) - j)))
    ((A.pl ℓ).T.shift_join ((G : ℝ) * padicValInt ℓ u) (A.map_stab ℓ ((E.ef ((s : ℚ), 1)).step ((E.total_rank_sum : ℝ) - j - G * k)))) ≤
    A.prime_local_relation_measure ℓ (padic_matrix_height_bounds.ev 0 (j + 1)) (E.atom_collection (j + 1))

def existence_of_good_step : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (k : ℕ) (E : bounded_matrix_family A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 →
  (u : ℤ) ∣ s → E.twisted_all_steps_in_complement (0, 1) → E.twisted_all_steps_in_complement ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
    L * strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum A u G ((E.ef (0, 1)).step a) ((E.ef ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ energy_sum_def d E

def analytic_diophantine_approximation : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (q : Nat.Primes) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (n : A.X q),
  (∀ T, A.local_weight_at_prime q (witt_vector_main_existence A g T) (g • n) = A.local_weight_at_prime q T n) ∧ (∀ T, A.sub_module_closure_inductive T → product_over_j d q (g • n) (witt_vector_main_existence A g T) = product_over_j d q n T) ∧
  (∀ y, A.finite_step_range_condition y → dual_weighted_def d q (g • n) (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y) = dual_weighted_def d q n y) ∧
  ∀ y z, A.mod_index q (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y) (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g z) = A.mod_index q y z

def iterated_tower_bounds : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).atom_2 n = 0 → (A.pl q).atom_2 n' = 0 →
  (∀ T, |product_over_j d q n T - product_over_j d q n' T| ≤ Real.log q * dist n n') ∧
  (∀ y, |dual_weighted_def d q n y - dual_weighted_def d q n' y| ≤ Real.log q * (norm_from_origin y.shift_by_neg_mean * dist n n')) ∧
  (∀ S T : A.M.Sub Unit, |A.local_weight_at_prime q S n - A.local_weight_at_prime q T n| ≤ √(valued_lattice.join_meet_val_diff S T) * dist n chain_of_boxes.o) ∧
  (∀ y, A.finite_step_range_condition y → -dual_weighted_def d q n y ≤ Real.log q * dist n chain_of_boxes.o * norm_from_origin y.shift_by_neg_mean) ∧
  ∀ y w : A.M.F, dual_weighted_def d q ((A.pl q).scale_selection w) y ≤ d.D y - Real.log q * inner_product_form y.shift_by_neg_mean w.shift_by_neg_mean

def approximation_hypotheses_valuation_definitions : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (q : Nat.Primes) (n : A.X q), (A.pl q).atom_2 n = 0 →
  (∀ (T : A.M.Sub Unit) (c : ℝ≥0), dual_weighted_def d q n (c • step_function_structure_entropy_decomposition_determinant.ite_one_zero T) = -(c * product_over_j d q n T)) ∧
  ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.joint_deficiency_lower_bound C → 1 ≤ R → A.finite_step_range_condition y → A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R →
    dual_weighted_def d q n (y ⊞₂ z) ≤ dual_weighted_def d q n y + dual_weighted_def d q n z + C * R * Real.log (2 * R)

def diophantine_approximation_and_covering : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.sub_module_closure_inductive S → A.sub_module_closure_inductive T →
  0 ≤ prime_excluded_weighted_sum_group_action_invariance A q S T ∧ product_over_j d q n S + product_over_j d q n T + prime_excluded_weighted_sum_group_action_invariance A q S T ≤ product_over_j d q n (S ⊔ T) + product_over_j d q n (S ⊓ T) + 4

def polynomial_pairing : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ),
  (A.pl q).atom_2 n = 0 → A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → 0 < L →
  A.finite_step_range_condition (measure_minkowski_constructions.parameter_conditions.lower_step_map (a : ℝ) (L : ℝ≥0) y) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (measure_minkowski_constructions.parameter_conditions.lower_step_map (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
  d.D (measure_minkowski_constructions.parameter_conditions.lower_step_map (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧ norm_from_origin (measure_minkowski_constructions.parameter_conditions.lower_step_map (a : ℝ) (L : ℝ≥0) y).shift_by_neg_mean ≤ norm_from_origin y.shift_by_neg_mean ∧
  (∀ P, A.res_functorial_map P (measure_minkowski_constructions.parameter_conditions.lower_step_map (a : ℝ) (L : ℝ≥0) y) = measure_minkowski_constructions.parameter_conditions.lower_step_map (a : ℝ) (L : ℝ≥0) (A.res_functorial_map P y)) ∧
  ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
    dual_weighted_def d q n (measure_minkowski_constructions.parameter_conditions.lower_step_map (a : ℝ) (L : ℝ≥0) y) - dual_weighted_def d q n y ≤ L * product_over_j d q n (y.step c)

def valuation_power_ratio : Prop := ∀ (A : adelic_structure) (_ : entropy_structure A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
  (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum A m φ U U' ≤ strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum A m φ' U U') ∧
  (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m →
    strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum A m φ (U ⊔ U') V ≤ strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum A m φ U V + strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum A m φ U' V + prime_excluded_weighted_sum_group_action_invariance A q U U' ∧
    strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum A m φ V (U ⊓ U') ≤ strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum A m φ V U + strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum A m φ V U' + prime_excluded_weighted_sum_group_action_invariance A q U U') ∧
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
    Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
    ∑ f, (Real.log (m f) * φ f * valued_lattice.rel U U' - strong_approximation_and_wronskian_axioms_bundle.truncated_log_weighted_sum A (m f) (φ f) U U') ≤ prime_excluded_weighted_sum_group_action_invariance A q U U'

def basis_existence_decomposition : Prop := ∀ (L : Type) [Lattice L] (α : Type) (v : α → L) (ok : α → Prop) (f : L → ℝ) (j : L → L → ℝ) (e : ℝ) (N : ℕ),
  0 ≤ e → (∀ a, ok a → -e ≤ f (v a)) → (∀ x : boolean_formula α, x.holds_free_lattice_evaluation ok → strong_approximation_and_wronskian_axioms_bundle.tree_leaf_count_rational_projection_lattice_bounds x ≤ N → f (x.eval v) ≤ e) →
  (∀ x x' : boolean_formula α, x.holds_free_lattice_evaluation ok → x'.holds_free_lattice_evaluation ok → 0 ≤ j (x.eval v) (x'.eval v) ∧
    f (x.eval v) + f (x'.eval v) + j (x.eval v) (x'.eval v) ≤ f (x.eval v ⊔ x'.eval v) + f (x.eval v ⊓ x'.eval v) + e) →
  (∀ x : boolean_formula α, x.holds_free_lattice_evaluation ok → strong_approximation_and_wronskian_axioms_bundle.tree_leaf_count_rational_projection_lattice_bounds x ≤ N → -f (x.eval v) ≤ (3 * strong_approximation_and_wronskian_axioms_bundle.tree_leaf_count_rational_projection_lattice_bounds x - 2) * e) ∧
  ∀ x x' : boolean_formula α, x.holds_free_lattice_evaluation ok → x'.holds_free_lattice_evaluation ok → strong_approximation_and_wronskian_axioms_bundle.tree_leaf_count_rational_projection_lattice_bounds x + strong_approximation_and_wronskian_axioms_bundle.tree_leaf_count_rational_projection_lattice_bounds x' ≤ N →
    j (x.eval v) (x'.eval v) ≤ 3 * (strong_approximation_and_wronskian_axioms_bundle.tree_leaf_count_rational_projection_lattice_bounds x + strong_approximation_and_wronskian_axioms_bundle.tree_leaf_count_rational_projection_lattice_bounds x') * e

end bounded_height_framework.E.global_zeta_properties
