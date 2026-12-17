import Proofs.schmidt_subspace_approximation

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.P
open matrix_quadratic_form_bounds Matrix Complex
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym main_result_3_2 transcendence_flatness_framework tau_shifted_sum positive_definite_endomorphism)
variable {g : ℕ}

abbrev analytic_group_data (g : ℕ) := Fin g → ℂ
def test_data (F : analytic_group_data g → ℂ) : Prop := ∃ C : ℝ, ∀ u : Fin g → ℝ, ‖F fun i => u i‖ ≤ C * Real.exp (C * ‖u‖)
def sum_is_type_fn (Λ : ℕ) (a b : Fin g → ℝ) (F : analytic_group_data g → ℂ) (v : upper_triangle_function g) : ℂ :=
  ∑' n : Fin g → ℤ, let u : analytic_group_data g := fun j => a j + Λ * n j
    F u * ex (u ⬝ᵥ sym v *ᵥ u / 2 + u ⬝ᵥ fun j => (b j : ℂ))
def theta_shifted_by_characteristic (M : ℕ) (c : extended_index_type_sieve_bilinear_intersection_axioms g M) (F : analytic_group_data g → ℂ) (v : upper_triangle_function g) : ℂ :=
  ex ((∑ j, ((c (.inr j) : ℕ) : ℂ) * (c (.inl j) : ℕ)) / (2 * M ^ 2)) *
    sum_is_type_fn 1 (fun j => -((c (.inr j) : ℕ) : ℝ) / M) (fun j => ((c (.inl j) : ℕ) : ℝ) / M) F v
def relation_data_fast_growing_bounds_algebraic (M : ℕ) (k : Fin g → ℤ) (c : fin_g_coproduct g → ℕ) (F : analytic_group_data g → ℂ) (v : upper_triangle_function g) : ℂ :=
  sum_is_type_fn (M / 2) (fun j => k j - (c (.inr j) % 2 : ℕ) / M) (fun j => (c (.inl j) % 2 : ℕ) / M) F v
structure mu_axioms (μ : (analytic_group_data g → ℂ) → upper_triangle_function g → ℂ) : Prop where
  add : ∀ F F', test_data F → test_data F' → ∀ v ∈ transcendence_flatness_framework g, μ (F + F') v = μ F v + μ F' v
  smul : ∀ (z : ℂ) F v, μ (z • F) v = z * μ F v
  and_of_pred : ∀ F, test_data F → AnalyticOnNhd ℂ (μ F) (transcendence_flatness_framework g)
  frame_derivation_id : ∀ F, test_data F → ∀ v ∈ transcendence_flatness_framework g, ∀ Δ, fderiv ℂ (μ F) v Δ = Real.pi * I * μ (fun u => u ⬝ᵥ sym Δ *ᵥ u * F u) v
  gen : ∀ (w : analytic_group_data g) (k : ℕ), ∀ v ∈ transcendence_flatness_framework g, ∀ x : ℂ, HasDerivAt (fun x => μ (fun u => (u ⬝ᵥ w) ^ k * exp (u ⬝ᵥ x • w)) v)
    (μ (fun u => (u ⬝ᵥ w) ^ (k + 1) * exp (u ⬝ᵥ x • w)) v) x
def e_anticommutation (i : Option (Fin g)) : Fin g → ℤ := i.elim 0 fun i => Pi.single i 1
variable (M : ℕ)
def spec_condition_a (v : upper_triangle_function g) : ℂ := relation_data_fast_growing_bounds_algebraic M 0 0 1 v
def theta_matrix_first_moment (v : upper_triangle_function g) : valuation_ring_structure g := of fun i j => relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some i)) 0 (fun u => u j) v / relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some i)) 0 1 v
def mul_mem_pow_subgroup (v : upper_triangle_function g) : valuation_ring_structure g := of fun i j => relation_data_fast_growing_bounds_algebraic M 0 0 (fun u => u i * u j) v / spec_condition_a M v
def place_product_bound (v : upper_triangle_function g) : valuation_ring_structure g := (theta_matrix_first_moment M v)⁻¹ᵀ * mul_mem_pow_subgroup M v * (theta_matrix_first_moment M v)⁻¹
def r_log_bound (k : Fin g → ℤ) (v : upper_triangle_function g) : ℂ :=
  log (relation_data_fast_growing_bounds_algebraic M k 0 1 v / ex ((fun j => (k j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (k j : ℂ)) / 2)) / (2 * Real.pi * I)
def teichmuller_product (v : upper_triangle_function g) : upper_triangle_function g := fun p => r_log_bound M (e_anticommutation (some p.1.1) + e_anticommutation (some p.1.2)) v - r_log_bound M (e_anticommutation (some p.1.1)) v -
  r_log_bound M (e_anticommutation (some p.1.2)) v + r_log_bound M 0 v
def exists_renaming_subgroup (v : upper_triangle_function g) : real_matrix g ℂ := (fromBlocks 1 (sym v) 0 1 : real_matrix g ℂ) *
  (fromBlocks 1 0 ((2 * Real.pi * I : ℂ) • mul_mem_pow_subgroup M v) 1 : real_matrix g ℂ) *
  fromBlocks (theta_matrix_first_moment M v)⁻¹ 0 0 (theta_matrix_first_moment M v)ᵀ
def shifted_basis_vector (p : finset_inr_univ g) (v : upper_triangle_function g) : upper_triangle_function g := main_result_3_2 ((theta_matrix_first_moment M v)⁻¹ * sym (Pi.single p 1) * (theta_matrix_first_moment M v)⁻¹ᵀ)
def taylor_expand_map (v : upper_triangle_function g) : Matrix (finset_inr_univ g) (finset_inr_univ g) ℂ := of fun p k => (shifted_basis_vector M p v + fderiv ℂ (teichmuller_product M) v (shifted_basis_vector M p v)) k
def projected_coordinate (v : upper_triangle_function g) (i : Fin g) (u : analytic_group_data g) : ℂ := (u ᵥ* (theta_matrix_first_moment M v)⁻¹) i
abbrev theta_nonvanishing_bound (g M : ℕ) := extended_index_type_sieve_bilinear_intersection_axioms g M ⊕ extended_index_type_sieve_bilinear_intersection_axioms g M × Fin g ⊕ (Option (Fin g) × Option (Fin g)) × extended_index_type_sieve_bilinear_intersection_axioms g M
def weighted_root_sum : theta_nonvanishing_bound g M → upper_triangle_function g → ℂ
  | .inl c => fun v => theta_shifted_by_characteristic M c 1 v / spec_condition_a M v
  | .inr (.inl (c, i)) => fun v => theta_shifted_by_characteristic M c (projected_coordinate M v i) v / spec_condition_a M v
  | .inr (.inr (k, c)) => fun v => spec_condition_a M v / relation_data_fast_growing_bounds_algebraic M (e_anticommutation k.1 + e_anticommutation k.2) (fun i => c i) 1 v
def period_matrix_col1 (v : upper_triangle_function g) (i j : Fin g) (u : analytic_group_data g) : ℂ := projected_coordinate M v i u * projected_coordinate M v j u - place_product_bound M v i j
def third_moment_residual (v : upper_triangle_function g) (i j k : Fin g) (u : analytic_group_data g) : ℂ := projected_coordinate M v i u * projected_coordinate M v j u * projected_coordinate M v k u -
  (place_product_bound M v i j * projected_coordinate M v k u + place_product_bound M v i k * projected_coordinate M v j u + place_product_bound M v j k * projected_coordinate M v i u)
def fourth_moment_residual (v : upper_triangle_function g) (i j k l : Fin g) (u : analytic_group_data g) : ℂ := period_matrix_col1 M v i j u * period_matrix_col1 M v k l u -
  (place_product_bound M v i k * period_matrix_col1 M v j l u + place_product_bound M v i l * period_matrix_col1 M v j k u + place_product_bound M v j k * period_matrix_col1 M v i l u + place_product_bound M v j l * period_matrix_col1 M v i k u) -
  (place_product_bound M v i k * place_product_bound M v j l + place_product_bound M v i l * place_product_bound M v j k)
def delta_integrality_condition (g M : ℕ) : Prop := iterated_power_tower_bounded_height_finiteness 3 (g + 8) ≤ M ∧ 4 ∣ M

def analytic_framework_hypotheses : Prop := ∀ g, (∀ z : ℂ, test_data fun _ : analytic_group_data g => z) ∧ (∀ w : analytic_group_data g, test_data (fun u => u ⬝ᵥ w) ∧ test_data fun u => exp (u ⬝ᵥ w)) ∧
  (∀ F F' : analytic_group_data g → ℂ, test_data F → test_data F' → test_data (F + F') ∧ test_data (F * F')) ∧ reduction_structure_residue_map_module_structure g ⊆ transcendence_flatness_framework g ∧ IsOpen (reduction_structure_residue_map_module_structure g) ∧ Convex ℝ (reduction_structure_residue_map_module_structure g) ∧
  (∀ Λ (a b : Fin g → ℝ), 0 < Λ → mu_axioms (sum_is_type_fn Λ a b)) ∧ ∀ M (c : extended_index_type_sieve_bilinear_intersection_axioms g M) (v : upper_triangle_function g), mu_axioms (theta_shifted_by_characteristic M c) ∧
    theta_shifted_by_characteristic M c 1 v = rational_theta_series M (sym v) c ∧ ∀ j, theta_shifted_by_characteristic M c (fun u => u j) v = tau_shifted_sum (sym v) (fun i => ((c i : ℕ) : ℂ) / M) j
def box_closure_properties : Prop := ∀ g M (k : Fin g → ℤ) (c : fin_g_coproduct g → ℕ), 0 < M → 2 ∣ M → ∃ z : extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ,
  (∀ d, z d ≠ 0 → ∀ i, (d i : ℕ) % 2 = c i % 2) ∧ ∀ F, test_data F → ∀ v ∈ transcendence_flatness_framework g, relation_data_fast_growing_bounds_algebraic M k c F v = ∑ d, z d * theta_shifted_by_characteristic M d F v
def int_mv_polynomial_eval (z u : analytic_group_data g) : ℂ := exp (u ⬝ᵥ z)
def bilinear_decomposition_property : Prop := ∀ g M (c : Fin 4 → extended_index_type_sieve_bilinear_intersection_axioms g M), 0 < M → 2 ∣ M → (∀ i, 2 ∣ ∑ r, (c r i : ℕ)) → ∃ z : (Fin 4 → extended_index_type_sieve_bilinear_intersection_axioms g M) → ℂ,
  ∀ v ∈ transcendence_flatness_framework g, ∀ s t : analytic_group_data g, theta_shifted_by_characteristic M (c 0) (int_mv_polynomial_eval s) v * theta_shifted_by_characteristic M (c 1) (int_mv_polynomial_eval t) v * theta_shifted_by_characteristic M (c 2) 1 v * theta_shifted_by_characteristic M (c 3) 1 v =
    ∑ d, z d * (theta_shifted_by_characteristic M (d 0) (int_mv_polynomial_eval ((1 / 2 : ℂ) • (s + t))) v * theta_shifted_by_characteristic M (d 1) (int_mv_polynomial_eval ((1 / 2 : ℂ) • (s + t))) v *
      (theta_shifted_by_characteristic M (d 2) (int_mv_polynomial_eval ((1 / 2 : ℂ) • (s - t))) v * theta_shifted_by_characteristic M (d 3) (int_mv_polynomial_eval ((1 / 2 : ℂ) • (s - t))) v))
def TM : Prop := ∀ g (w w' : upper_triangle_function g → ℝ) (f f' : upper_triangle_function g → ℂ), (∀ z : ℂ, bounded_degree_condition_witness_weighted_valuation (fun _ : upper_triangle_function g => ‖z‖) fun _ => z) ∧
  (∀ i j, bounded_degree_condition_witness_weighted_valuation (fun v : upper_triangle_function g => 3 * not_of_pred g ^ 2 * tail_2 v j j ^ 2) fun v => sym v i j) ∧ (bounded_degree_condition_witness_weighted_valuation w f → ((∀ v ∈ reduction_structure_residue_map_module_structure g, w v ≤ w' v) → bounded_degree_condition_witness_weighted_valuation w' f) ∧
    (Set.EqOn f f' (reduction_structure_residue_map_module_structure g) → bounded_degree_condition_witness_weighted_valuation w f') ∧ (bounded_degree_condition_witness_weighted_valuation w' f' → bounded_degree_condition_witness_weighted_valuation (w + w') (f + f') ∧ bounded_degree_condition_witness_weighted_valuation (2 * (w * w')) (f * f')) ∧
    ((∀ v ∈ reduction_structure_residue_map_module_structure g, w v ≤ 1 / 2) → bounded_degree_condition_witness_weighted_valuation 2 (fun v => (1 + f v)⁻¹) ∧ bounded_degree_condition_witness_weighted_valuation (2 * w) fun v => log (1 + f v))) ∧
  ∀ D : upper_triangle_function g → valuation_ring_structure g, (∀ i j, bounded_degree_condition_witness_weighted_valuation (fun _ => 1 / (not_of_pred g : ℝ)) fun v => D v i j) →
    (∀ v ∈ reduction_structure_residue_map_module_structure g, (1 + D v).det ≠ 0) ∧ ∀ i j, bounded_degree_condition_witness_weighted_valuation 2 fun v => (1 + D v)⁻¹ i j
def shifted_gaussian_approximation : Prop := ∀ g Λ (a b : Fin g → ℝ) (l : List (Fin g)), iterated_power_tower_bounded_height_finiteness 2 (g + 8) ≤ Λ → (∀ j, |a j| ≤ 3) → l.length ≤ 2 →
  bounded_degree_condition_witness_weighted_valuation (fun v => (l.map fun j => (tail_2 v j j ^ 2)⁻¹).prod / Λ) fun v => sum_is_type_fn Λ a b (fun u => (l.map fun j => u j - a j).prod) v /
    ex ((fun j => (a j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (a j : ℂ)) / 2 + ∑ j, (a j : ℂ) * b j) - if l = [] then 1 else 0
def nondegeneracy_and_determinant_conditions_theta_series_analytic_framework : Prop := ∀ g M, delta_integrality_condition g M → (∀ p, bounded_degree_condition_witness_weighted_valuation (fun _ => 1 / (not_of_pred g : ℝ) ^ 4) fun v : upper_triangle_function g => teichmuller_product M v p) ∧
  (∀ i j, bounded_degree_condition_witness_weighted_valuation (fun _ => 4) fun v : upper_triangle_function g => (exists_renaming_subgroup M v * (fromBlocks 1 (-sym (v + teichmuller_product M v)) 0 1 : real_matrix g ℂ)) i j) ∧ ∀ v ∈ reduction_structure_residue_map_module_structure g,
    (∀ i j c, relation_data_fast_growing_bounds_algebraic M (e_anticommutation i + e_anticommutation j) c 1 v ≠ 0) ∧ (theta_matrix_first_moment M v).det ≠ 0 ∧ (taylor_expand_map M v).det ≠ 0 ∧
    (∀ p, ex (v p + teichmuller_product M v p) = relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some p.1.1) + e_anticommutation (some p.1.2)) 0 1 v * spec_condition_a M v /
      (relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some p.1.1)) 0 1 v * relation_data_fast_growing_bounds_algebraic M (e_anticommutation (some p.1.2)) 0 1 v))
def implies_nondegeneracy : Prop := analytic_framework_hypotheses → TM → shifted_gaussian_approximation → nondegeneracy_and_determinant_conditions_theta_series_analytic_framework
def equivalence_invariance_statement : Prop := ∀ g M, delta_integrality_condition g M → ∀ (c : extended_index_type_sieve_bilinear_intersection_axioms g M) i j k l, place_type_measure_minkowski_constructions (weighted_root_sum M) 90 (fun v => theta_shifted_by_characteristic M c (period_matrix_col1 M v i j) v / spec_condition_a M v) ∧
  place_type_measure_minkowski_constructions (weighted_root_sum M) 90 (fun v => theta_shifted_by_characteristic M c (third_moment_residual M v i j k) v / spec_condition_a M v) ∧ place_type_measure_minkowski_constructions (weighted_root_sum M) 90 fun v => theta_shifted_by_characteristic M c (fourth_moment_residual M v i j k l) v / spec_condition_a M v
def implies_boundedness_of_ratios_theta_series_analytic_framework_2 : Prop := analytic_framework_hypotheses → box_closure_properties → bilinear_decomposition_property → nondegeneracy_and_determinant_conditions_theta_series_analytic_framework → equivalence_invariance_statement
def analytic_divisor_factorization : Prop := ∀ g M, delta_integrality_condition g M → (∀ a, AnalyticOnNhd ℂ (weighted_root_sum M a) (reduction_structure_residue_map_module_structure g)) ∧ ∀ p : finset_inr_univ g,
  (∀ a, place_type_measure_minkowski_constructions (weighted_root_sum M) 200 fun v => fderiv ℂ (weighted_root_sum M a) v (shifted_basis_vector M p v)) ∧ (∀ k, place_type_measure_minkowski_constructions (weighted_root_sum M) 200 fun v => taylor_expand_map M v p k) ∧
  ∃ Ω : upper_triangle_function g → real_matrix g ℂ, (∀ i j, place_type_measure_minkowski_constructions (weighted_root_sum M) 200 fun v => Ω v i j) ∧
    ∀ v ∈ reduction_structure_residue_map_module_structure g, ∀ i j, fderiv ℂ (fun u => exists_renaming_subgroup M u i j) v (shifted_basis_vector M p v) = (exists_renaming_subgroup M v * Ω v) i j
def implies_analyticity_conditions : Prop := analytic_framework_hypotheses → box_closure_properties → nondegeneracy_and_determinant_conditions_theta_series_analytic_framework → equivalence_invariance_statement → analytic_divisor_factorization
def existence_of_algebraic_dependence_polynomial : Prop := ∀ g M b, good_basis_data g M b → ∀ f f' : upper_triangle_function g → ℂ, place_type_measure_minkowski_constructions (weighted_root_sum M) b f → place_type_measure_minkowski_constructions (weighted_root_sum M) b f' → (∀ v ∈ reduction_structure_residue_map_module_structure g, f' v ≠ 0) →
  ∃ P : MvPolynomial (Option (finset_inr_univ g)) ℂ, P ≠ 0 ∧ P.totalDegree ≤ E 1 b ∧
    ∀ v ∈ reduction_structure_residue_map_module_structure g, MvPolynomial.eval (fun o => o.elim (f v / f' v) fun p => ex (v p + teichmuller_product M v p)) P = 0
def implies_polynomial_dependence : Prop := analytic_framework_hypotheses → box_closure_properties → nondegeneracy_and_determinant_conditions_theta_series_analytic_framework → existence_of_algebraic_dependence_polynomial
def implies_final_result : Prop := analytic_framework_hypotheses → nondegeneracy_and_determinant_conditions_theta_series_analytic_framework → analytic_divisor_factorization → existence_of_algebraic_dependence_polynomial → main_implication_approximation_growth_bounds

end approximation_growth_bounds.P
