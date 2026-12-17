import Proofs.bounded_degree_vanishing
import Proofs.approximation_growth_bounds
import Proofs.reduced_triangular_bound
import Proofs.lie_ideal_theta_series

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds
open matrix_quadratic_form_bounds Matrix Complex MvPolynomial
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym main_result_3_2 tau_shifted_sum)
open matrix_quadratic_form_bounds.N (reduced_triangular_form_membership subgroup_map)
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def closure_under_ops_analytic_closure_operations bounded_growth_embeddings succ_from_bound)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def growth_param_conditions (R : ℕ) : Prop := 65536 ≤ R
def E : ℕ → ℕ → ℕ
  | 0, R => R
  | k + 1, R => iterated_power_tower_bounded_height_finiteness (E k R) (E k R)

def gt_implies_trivial_gt (M : ℕ) (c : Fin g → extended_index_type_sieve_bilinear_intersection_axioms g M) (τ : valuation_ring_structure g) : ℂ :=
  (of fun j a => tau_shifted_sum τ (fun i => ((c a i : ℕ) : ℂ) / M) j).det
structure good_basis_data (g M b : ℕ) : Prop where
  low : iterated_power_tower_bounded_height_finiteness 3 (g + 8) ≤ M
  le : M ≤ b ∧ M ^ (2 * g) ≤ b
  dvd : 64 ∣ M
  fin_prod_embedding : filtration_pair g M (all_valid_partitions_finset g M)
  implies_4 : galois_conjugation_condition g M
  as : lie_algebra_analytic_bound g M
  red : (∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, reduced_triangular_form_membership (H_det_one γ.1 τ)) ∧ (∀ τ : valuation_ring_structure g, reduced_triangular_form_membership τ → hermite_reduction_conditions (1 / subgroup_map g) τ) ∧ subgroup_map g ≤ b
  base : Base g M (1 / N.subgroup_map g) (all_valid_partitions_finset g M)
  decay : ∀ τ : valuation_ring_structure g, hermite_reduction_conditions (1 / N.subgroup_map g) τ → (∃ i, 1 / (b : ℝ) ≤ ‖rational_theta_series M τ i‖) ∧ (∀ i, ‖rational_theta_series M τ i‖ ≤ b) ∧
    ∀ T ∈ all_valid_partitions_finset g M, ‖∏ i ∈ T, rational_theta_series M τ i‖ ≤ b * Real.exp (-(1 / (b : ℝ) * ∑ i, (τ i i).im))
  sz : ∀ (τ : valuation_ring_structure g) (k : field_structure_def) [NumberField k] (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (y : extended_index_type_sieve_bilinear_intersection_axioms g M → k), closure_under_ops_analytic_closure_operations M k τ → rational_theta_series M τ c₀ ≠ 0 →
    (∀ c, (y c : ℂ) = boltzmann_factor M c₀ τ c) →
    Height.logHeight y ≤ b * (Module.finrank ℚ k : ℝ) ^ b * (1 + Real.log |(NumberField.discr k : ℝ)|)
  rel_zero_explicit_form : ∀ c : Option (Option (finset_inr_univ g)) → extended_index_type_sieve_bilinear_intersection_axioms g M, ∃ P : MvPolynomial (Option (Option (finset_inr_univ g))) ℤ, P ≠ 0 ∧ linear_recurrence_and_polynomial_bounds.T_structure P b (2 ^ b) ∧
    ∀ τ ∈ symm_implies g, ∀ s : ℂ, aeval (fun i => s * rational_theta_series M τ (c i)) P = 0
  bounded_homogeneous_vanishing : ∀ (e : Fin g → extended_index_type_sieve_bilinear_intersection_axioms g M) (c : Option (finset_inr_univ g) → extended_index_type_sieve_bilinear_intersection_axioms g M), ∃ P : MvPolynomial (Option (Option (finset_inr_univ g))) ℂ,
    P ≠ 0 ∧ P.totalDegree ≤ b ∧ ∀ τ ∈ symm_implies g, ∀ s : ℂ,
      eval (fun o => o.elim (s ^ (g + 2) * gt_implies_trivial_gt M e τ) fun i => s * rational_theta_series M τ (c i)) P = 0
def base_data_existence_prop : Prop := ∀ g M, 0 < M → tag_of g ∣ M → good_basis_data g M (E 20 M)

def lie_lattice_approximation_property (g : ℕ) (c C : ℝ) : Prop := ∀ (𝔩 : Lie g) τ N, hermite_reduction_conditions c τ → compatible_tau_lie 𝔩 τ →
  is_dense_orbit_condition (𝔩 : Set (real_matrix g ℚ)) N → ∃ v : indexed_function g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
    ∀ A : real_matrix g ℤ, int_to_rat_matrix (primrec_fst_of_tuple v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • int_to_rat_matrix A - int_to_rat_matrix (primrec_fst_of_tuple v A)) * Y).trace = 0
def subalgebra_existence_property (g M b : ℕ) : Prop := ∀ d : ℕ, ∀ τ ∈ symm_implies g, bounded_degree_ultraproduct_valuation_measure ⊥ M d τ →
  ∃ (𝔥 : Lie g) (N : ℕ), good_sequence_properties 𝔥 τ ∧ ex_mem_degree_sum 𝔥 τ = sd τ ∧ is_dense_orbit_condition (𝔥 : Set (real_matrix g ℚ)) N ∧ N ≤ b * d ^ b
def dense_point_existence (g M : ℕ) (𝔉 : valuation_ring_structure g → Prop) (C : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) (V : Set (valuation_ring_structure g)), 0 < e →
  coeff_bounded_radical_ideal Set.univ M δ V → ∀ (T : ℝ) (S : Finset (valuation_ring_structure g)) (v : valuation_ring_structure g → indexed_function g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ good_matrix_predicate ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → valuation_ring_structure g) (w : ℂ → indexed_function g ℂ),
      germ_structure_main_theorem τ ∧ structure_differentiable_at_zero (zero_adjoined_range w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ is_algebraically_dependent 1 (zero_adjoined_range w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ good_matrix_predicate (w t) (τ t)
def reduction_exists : Prop := ∀ g M 𝒯 (𝔉 : valuation_ring_structure g → Prop) (c : ℝ) (b : ℕ) (C : ℕ → ℕ → ℕ), filtration_pair g M 𝒯 → galois_conjugation_condition g M → lie_algebra_analytic_bound g M →
  16 ≤ b → M ≤ b → M ^ (2 * g) ≤ b → 0 < c → (∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, 𝔉 (H_det_one γ.1 τ)) → (∀ τ, 𝔉 τ → hermite_reduction_conditions c τ) →
  lie_lattice_approximation_property g c b → subalgebra_existence_property g M b → dense_point_existence g M 𝔉 C →
    height_bounded_by g M (fun δ e => (iterated_power_tower_bounded_height_finiteness 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def analytic_bound_hypothesis : Prop := ∀ g (c : ℝ) R, growth_param_conditions R → g ≤ R → 0 < c → c⁻¹ ≤ R → lie_lattice_approximation_property g c (E 12 R)

def not_of_pred (g : ℕ) : ℕ := 2 ^ (g + 4) ^ 2
def tail_2 (v : upper_triangle_function g) (i j : Fin g) : ℝ := (sym v i j).im
def reduction_structure_residue_map_module_structure (g : ℕ) : Set (upper_triangle_function g) := {v | (∀ i, 1 < not_of_pred g * tail_2 v i i) ∧ (∀ i j, |tail_2 v i j| < not_of_pred g * tail_2 v i i) ∧
  (∀ m : Fin g → ℝ, m ≠ 0 → ∑ i, tail_2 v i i * m i ^ 2 < not_of_pred g * (m ⬝ᵥ (sym v).map im *ᵥ m)) ∧ ∀ p, |(v p).re| < 2}
def perturbation_weight (v Δ : upper_triangle_function g) : ℝ := ∑ p : finset_inr_univ g, ‖Δ p‖ / min (tail_2 v p.1.1 p.1.1) (tail_2 v p.1.2 p.1.2) ^ 2
def bounded_degree_condition_witness_weighted_valuation (w : upper_triangle_function g → ℝ) (f : upper_triangle_function g → ℂ) : Prop :=
  ∀ v ∈ reduction_structure_residue_map_module_structure g, AnalyticAt ℂ f v ∧ ‖f v‖ ≤ w v ∧ ∀ Δ, ‖fderiv ℂ f v Δ‖ ≤ w v * perturbation_weight v Δ
def place_type_measure_minkowski_constructions {ν : Type} (φ : ν → upper_triangle_function g → ℂ) (b : ℕ) (f : upper_triangle_function g → ℂ) : Prop :=
  ∃ P : MvPolynomial ν ℂ, P.totalDegree ≤ b ∧ ∀ v ∈ reduction_structure_residue_map_module_structure g, f v = eval (fun a => φ a v) P
structure structural_conditions (M b : ℕ) {ν : Type} [Fintype ν] (φ : ν → upper_triangle_function g → ℂ) (ψ : upper_triangle_function g → upper_triangle_function g) (δ : finset_inr_univ g → upper_triangle_function g → upper_triangle_function g)
    (G : upper_triangle_function g → real_matrix g ℂ) (s : upper_triangle_function g → ℂ) : Prop where
  card : Fintype.card ν ≤ b
  and_of_pred : ∀ a, AnalyticOnNhd ℂ (φ a) (reduction_structure_residue_map_module_structure g)
  small : ∀ p, bounded_degree_condition_witness_weighted_valuation (fun _ => 1 / (not_of_pred g : ℝ) ^ 4) fun v => ψ v p
  dual : ∀ k, ∀ v ∈ reduction_structure_residue_map_module_structure g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1
  orbit_set_is_closed : ∀ a k, place_type_measure_minkowski_constructions φ b fun v => fderiv ℂ (φ a) v (δ k v)
  lin : ∀ k, ∃ Ω : upper_triangle_function g → real_matrix g ℂ, (∀ i j, place_type_measure_minkowski_constructions φ b fun v => Ω v i j) ∧
    ∀ v ∈ reduction_structure_residue_map_module_structure g, ∀ i j, fderiv ℂ (fun u => G u i j) v (δ k v) = (G v * Ω v) i j
  sp : ∀ v ∈ reduction_structure_residue_map_module_structure g, (G v)ᵀ * J (Fin g) ℂ * G v = J (Fin g) ℂ ∧
    (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂ ∧ (G v).toBlocks₂₂.det ≠ 0
  mollified_bound : ∀ i j, bounded_degree_condition_witness_weighted_valuation (fun _ => b) fun v => (G v * (fromBlocks 1 (-sym (v + ψ v)) 0 1 : real_matrix g ℂ)) i j
  alg : ∀ a, ∃ P : MvPolynomial (Option (finset_inr_univ g)) ℂ, P ≠ 0 ∧ P.totalDegree ≤ b ∧
    ∀ v ∈ reduction_structure_residue_map_module_structure g, eval (fun o => o.elim (φ a v) fun p => ex (v p + ψ v p)) P = 0
  rational_theta_series : ∀ c, ∃ a, ∀ v ∈ reduction_structure_residue_map_module_structure g, s v ≠ 0 ∧ φ a v = s v * rational_theta_series M (sym v) c
def existence_of_structural_data (g M b : ℕ) : Prop := ∃ (ν : Type) (_ : Fintype ν) (φ : ν → upper_triangle_function g → ℂ), ∃ ψ δ G s, structural_conditions M b φ ψ δ G s
def main_implication_approximation_growth_bounds : Prop := ∀ g M b, good_basis_data g M b → existence_of_structural_data g M (E 2 b)
def parametrization_conditions (g M b : ℕ) : Prop := ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (zero_count_main.expressible_with_equality_constraint I)) (K : zero_count_main.local_data_structure_local_embedding_approximation_2 14)
  (τ : (I → ℝ) → valuation_ring_structure g) (s : complex_valued_function I), Fintype.card I ≤ b ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (zero_count_main.pull e))) ∧ Continuous τ ∧ Function.Injective τ ∧ (∀ t, τ t ∈ symm_implies g ∧ s t ≠ 0) ∧
  (∀ p, reduced_triangular_form_membership p → p ∈ Set.range τ) ∧ (∀ i j, re_im_in_power_of_W L b fun t => τ t i j) ∧ ∀ c, re_im_in_power_of_W L b fun t => s t * rational_theta_series M (τ t) c
def carlson_prop : Prop := ∀ g M b, iterated_power_tower_bounded_height_finiteness 3 (g + 8) ≤ b → existence_of_structural_data g M b → parametrization_conditions g M (E 1 b)
def analytic_curve_existence_approximation_growth_bounds : Prop := ∀ (κ ι : Type) [Fintype κ] (f : ι → (κ → ℂ) → ℂ) (h : (κ → ℂ) → ℂ), (∀ i, AnalyticAt ℂ (f i) 0) →
  AnalyticAt ℂ h 0 → (∃ᶠ x in nhds 0, h x ≠ 0 ∧ ∀ i, f i x = 0) → ∃ γ : ℂ → κ → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧
    (∀ i, ∀ᶠ s in nhds 0, f i (γ s) = 0) ∧ ¬ ∀ᶠ s in nhds 0, h (γ s) = 0
def property_with_bound : Prop := ∀ g M b, 0 < M → iterated_power_tower_bounded_height_finiteness 3 (g + 8) ≤ b → parametrization_conditions g M b →
  dense_point_existence g M reduced_triangular_form_membership fun δ e => iterated_power_tower_bounded_height_finiteness (16 * g ^ 4 + 27) (δ + e + b)

def lie_algebra_divisibility_approximation_growth_bounds_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : ℕ), growth_param_conditions R → Fintype.card ι ≤ R → ∃ c ≤ E 2 R,
  ∀ (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q δ : ℕ) (𝒰 : Set (Matrix ι ι ℤ)), bilinear_form_shift_operator.closed_under_commutators (𝔫 : Set (Matrix ι ι ℚ)) →
  0 < q → 0 < δ → (∀ u ∈ 𝒰, IsCoprime u.det q ∧ bilinear_form_shift_operator.setwise_intertwiner_property (𝔫 : Set (Matrix ι ι ℚ)) q u) →
  (∀ q' : ℕ, q' ∣ q → ∀ x, bilinear_form_shift_operator.int_matrix_to_rat_bilinear_form_shift_operator x ∈ 𝔫 → (∀ u ∈ 𝒰, (q' : ℤ) ∣ (u * x).trace) → ∀ i j, (q' : ℤ) ∣ δ * x i j) →
  ∀ x, bilinear_form_shift_operator.int_matrix_to_rat_bilinear_form_shift_operator x ∈ 𝔫 → (∀ y, bilinear_form_shift_operator.int_matrix_to_rat_bilinear_form_shift_operator y ∈ 𝔫 → (q : ℤ) ∣ (x * y).trace) →
    ∀ i j, (q : ℤ) ∣ ((c.factorial * δ) ^ c : ℕ) * x i j
def polynomial_vanishing_implies_solution (g M b : ℕ) : Prop := ∀ c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M, ∃ 𝓔 : Finset (MvPolynomial (Option (extended_index_type_sieve_bilinear_intersection_axioms g M)) ℤ),
  (∀ f ∈ 𝓔, linear_recurrence_and_polynomial_bounds.T_structure f b (2 ^ b)) ∧ (∀ τ ∈ symm_implies g, rational_theta_series M τ c₀ ≠ 0 → ∀ f ∈ 𝓔,
    aeval (fun o : Option (extended_index_type_sieve_bilinear_intersection_axioms g M) => o.elim (ex (1 / (8 * M ^ 2))) (boltzmann_factor M c₀ τ)) f = 0) ∧
  ∀ x : extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (extended_index_type_sieve_bilinear_intersection_axioms g M) => o.elim (ex (1 / (8 * M ^ 2))) x) f = 0) →
    (∃ T, number_theoretic_transfer.covering_set_property T ∧ ∀ c ∈ T, x c ≠ 0) → ∃ τ ∈ symm_implies g, rational_theta_series M τ c₀ ≠ 0 ∧ boltzmann_factor M c₀ τ = x
def bounded_truncation_existence (g M c : ℕ) : Prop := ∀ (τ : valuation_ring_structure g) k η, closure_under_ops_analytic_closure_operations M k τ → bounded_growth_embeddings M k τ η →
  ∃ N, matrix_bound_from_data.low_rank_decomposition_circuit_complexity_encoding_3 τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def descent_with_bound (g M c : ℕ) : Prop := ∀ (τ : valuation_ring_structure g) k 𝔫 X, closure_under_ops_analytic_closure_operations M k τ → stewart_theorem_identity 𝔫 τ → 𝔫 ≤ minimal_sub_object τ → 𝔫 ≠ ⊥ →
  is_dense_orbit_condition (succ_from_bound 𝔫) X → ∃ (τ₁ : valuation_ring_structure g) (k₁ : field_structure_def), closure_under_ops_analytic_closure_operations M k₁ τ₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (minimal_sub_object τ₁) < Module.finrank ℚ (minimal_sub_object τ) ∧ ∀ N₁, matrix_bound_from_data.low_rank_decomposition_circuit_complexity_encoding_3 τ₁ N₁ → ∃ N, matrix_bound_from_data.low_rank_decomposition_circuit_complexity_encoding_3 τ N ∧ N ≤ (X + N₁ + 2) ^ c
def alternative_bound_or_subalgebra (g M c : ℕ) : Prop := ∀ (τ : valuation_ring_structure g) k N, closure_under_ops_analytic_closure_operations M k τ → matrix_bound_from_data.low_rank_decomposition_circuit_complexity_encoding_3 τ N →
  bounded_growth_embeddings M k τ ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (𝔫 : Lie g) (X : ℕ), 𝔫 ≠ ⊥ ∧
    bilinear_form_shift_operator.closed_under_commutators (succ_from_bound 𝔫) ∧ 𝔫 ≤ minimal_sub_object τ ∧ compatible_tau_lie 𝔫 τ ∧ is_dense_orbit_condition (succ_from_bound 𝔫) X ∧
      (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def combined_conditions_hold_approximation_growth_bounds : Prop := ∀ g M b, good_basis_data g M b → bounded_truncation_existence g M (E 30 b) ∧ descent_with_bound g M (E 30 b)
def main_estimate_from_conditions : Prop := ∀ g M b, good_basis_data g M b → number_theoretic_transfer.growth_parameters g M → polynomial_vanishing_implies_solution g M (E 8 b)
def full_hypothesis_bundle_approximation_growth_bounds (g M b : ℕ) : Prop := good_basis_data g M b ∧ bounded_truncation_existence g M b ∧ polynomial_vanishing_implies_solution g M b
def alternative_bound_from_bundle : Prop := ∀ g M b, number_theoretic_transfer.growth_parameters g M → full_hypothesis_bundle_approximation_growth_bounds g M b → alternative_bound_or_subalgebra g M (E 40 b)
def coefficient_bound_approximation_growth_bounds : Prop := ∀ g M b, good_basis_data g M b → ∀ (τ : valuation_ring_structure g) k η, hermite_reduction_conditions (1 / subgroup_map g) τ → closure_under_ops_analytic_closure_operations M k τ → bounded_growth_embeddings M k τ η →
  ∀ i j, |cast_to_complex τ i j| ≤ E 4 b * ((Module.finrank ℚ k + 1) * η + 1)
def final_estimate : Prop := ∀ g M b, growth_param_conditions b → g ≤ b → 0 < M → M ≤ b → bounded_truncation_existence g M b → descent_with_bound g M b → alternative_bound_or_subalgebra g M b → subalgebra_existence_property g M (E 3 b)
def final_contradiction : Prop := base_data_existence_prop → reduction_exists → analytic_bound_hypothesis → main_implication_approximation_growth_bounds → carlson_prop → property_with_bound → combined_conditions_hold_approximation_growth_bounds → main_estimate_from_conditions → alternative_bound_from_bundle → final_estimate → reduction_axioms

end approximation_growth_bounds
