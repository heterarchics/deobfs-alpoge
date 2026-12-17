import Proofs.fast_growing_bounds_algebraic
import Proofs.fast_growing_bounds_algebraic_2
import Proofs.spectral_diophantine_framework
import Proofs.galois_descent_twist_analytic
import Proofs.transfer_structure_congruence
import Proofs.homogeneous_poly_degree_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.flatness_data Matrix MvPolynomial
open approximation_growth_bounds (definable_set_via_polynomials complex_structure_matrix)
open good_triples_height (parametric_algebraic_dependence)

def construction_data_foundations (D : flatness_data) (R : ℕ) : Prop := growth_param_conditions R ∧ choice_admissibility D.L R ∧ coordinate_integrality ℝ R D.y₀
def degree_bound_structure {σ τ : Type} (R : ℕ) (α : Matrix σ τ ℚ) : Prop := ∀ i j, vanishing_ideal_cone_geometry R (α i j)
def symmetric_positive_definite_imaginary {n : ℕ} (R : ℕ) (γ : gl_int n) : Prop := ∀ i j, |γ.1 i j| ≤ R ∧ |γ⁻¹.1 i j| ≤ R
def growth_parameters (M R : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ M ≤ R
structure lie_algebra_homomorphism_structure (D D' : flatness_data) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : vec_2 D'.n ℝ) : Prop where
  lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
  center_submodule : ad D'.L ℝ z * rational_to_real_matrix α = 0 ∧ D'.shift_deriv (D'.minimal_sub_object z) = ⊥
  mem : ∀ y ∈ D.X, rational_to_real_matrix α *ᵥ y + z ∈ D'.X
def pair_in_scaled_fiber_product {A κ κ' : Type} (X : Set A) (θ : A → κ → ℂ) (θ' : A → κ' → ℂ) (p : (κ → ℂ) × (κ' → ℂ)) : Prop :=
  ∃ y ∈ X, ∃ s s' : ℂ, s ≠ 0 ∧ s' ≠ 0 ∧ p = (s • θ y, s' • θ' y)
section
variable {D : flatness_data} (C : D.galois_descent_data_approximation_admissibility)
structure dimension_parameters (M b : ℕ) : Prop where
  r : C.r M ≤ b
  bs : ∃ k ≤ b, galois_descent_framework.indexing_structure M k (C.θ M)
  one : ∀ T ∈ C.𝒯 M, T.card = 1
  ζ : vanishing_ideal_cone_geometry b (C.ζ M)
  sc : ‖C.θ M D.y₀‖ = 1
def bounded_truncation_existence (c : ℕ) : Prop := ∀ y k η, C.closure_under_ops_analytic_closure_operations k y → C.bounded_growth_embeddings k y η → ∃ N, D.low_rank_decomposition_circuit_complexity_encoding_3 y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def alternative_bound_or_subalgebra (c : ℕ) : Prop := ∀ y k N, C.closure_under_ops_analytic_closure_operations k y → D.low_rank_decomposition_circuit_complexity_encoding_3 y N →
  C.bounded_growth_embeddings k y ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (U : rational_submodule D.n) (X : ℕ), U ≠ ⊥ ∧
    D.stewart_theorem_identity U y ∧ U ≤ D.minimal_sub_object y ∧ D.is_dense_orbit_condition U X ∧ (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def descent_with_bound (c : ℕ) : Prop := ∀ y k U X, C.closure_under_ops_analytic_closure_operations k y → D.stewart_theorem_identity U y → U ≤ D.minimal_sub_object y → U ≠ ⊥ →
  D.is_dense_orbit_condition U X → ∃ y₁ k₁, C.closure_under_ops_analytic_closure_operations k₁ y₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (D.minimal_sub_object y₁) < Module.finrank ℚ (D.minimal_sub_object y) ∧ ∀ N₁, D.low_rank_decomposition_circuit_complexity_encoding_3 y₁ N₁ → ∃ N, D.low_rank_decomposition_circuit_complexity_encoding_3 y N ∧ N ≤ (X + N₁ + 2) ^ c
def subalgebra_existence_property (b : ℕ) : Prop := ∀ d : ℕ, ∀ p ∈ D.X, matrix_quadratic_form_bounds.F.bounded_degree_ultraproduct_valuation_measure ⊥ d (C.θ 3 p) → ∃ N ≤ b * d ^ b, D.def_is_adelic_cover (D.neighborhood_set_construction p) N
variable (D)
def reduction_structure_residue_map_module_structure (b : ℕ) (y : vec_2 D.n ℝ) : Prop := ∃ P, symmetric_positive_definite_imaginary b P ∧ D.GoodValuationFamily P (1 / b) y
def uniform_bounded_approximation (b : ℕ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.tag_of 3, reduction_structure_residue_map_module_structure D b (H_det_one γ y)
def bounded_group_generation (M b : ℕ) : Prop := D.tag_of M ≤ Subgroup.closure {γ ∈ D.tag_of M | symmetric_positive_definite_imaginary b γ} ∧
  ∀ γ ∈ D.tag_of 1, ∃ t, symmetric_positive_definite_imaginary b t ∧ t ∈ D.tag_of 1 ∧ t⁻¹ * γ ∈ D.tag_of M
def lie_lattice_approximation_property (a b : ℕ) : Prop := ∀ U y N v, reduction_structure_residue_map_module_structure D a y → D.compatible_tau_lie U y → D.projection_structure_step_filtration_projection U N v → ∀ i j, |v i j| ≤ b * N ^ 2
def dense_point_existence {κ : Type} (θ : vec_2 D.n ℝ → κ → ℂ) (𝔉 : vec_2 D.n ℝ → Prop) (c : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) V, 0 < e →
  definable_set_via_polynomials D.X θ Set.univ δ V → ∀ (T : ℝ) (S : Finset (vec_2 D.n ℝ)) (v : vec_2 D.n ℝ → sq_matrix D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ D.good_matrix_predicate ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    c δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → vec_2 D.n ℝ) (w : ℂ → sq_matrix D.n ℂ),
      D.germ_structure_main_theorem y ∧ matrix_quadratic_form_bounds.structure_differentiable_at_zero (matrix_quadratic_form_bounds.zero_adjoined_range w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ matrix_quadratic_form_bounds.is_algebraically_dependent 1 (matrix_quadratic_form_bounds.zero_adjoined_range w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.good_matrix_predicate (w t) (y t)
def bounded_zero_count {κ : Type} (θ : vec_2 D.n ℝ → κ → ℂ) (b : ℕ) (c : ℕ → ℕ → ℕ) : Prop := ∃ 𝔉, (∀ y ∈ D.X, ∃ γ ∈ D.tag_of 3, 𝔉 (H_det_one γ y)) ∧
  (∀ U y N v, 𝔉 y → D.compatible_tau_lie U y → D.projection_structure_step_filtration_projection U N v → ∀ i j, |v i j| ≤ b * N ^ b) ∧ dense_point_existence D θ 𝔉 c
end

variable (F : ℕ → ℕ) (S : graded_system)
structure uniform_filtration_lift_structure : Prop where
  nm : ∀ D M R, construction_data_foundations D R → growth_parameters M R → dimension_parameters (S.C D) M (F R)
  subring_of_pairs : ∀ D D' α z M M' R, construction_data_foundations D R → construction_data_foundations D' R → growth_parameters M R → growth_parameters M' R → degree_bound_structure R α → coordinate_integrality ℝ R z → lie_algebra_homomorphism_structure D D' α z →
    complex_invariance (F R) (pair_in_scaled_fiber_product D.X ((S.C D).θ M) fun y => (S.C D').θ M' (rational_to_real_matrix α *ᵥ y + z))
def exists_auxiliary_structure : Prop := ∃ S, uniform_filtration_lift_structure F S
def covering_property_fast_growing_bounds_algebraic : Prop := ∀ n (L : structure_alt_jac n) R, growth_param_conditions R → choice_admissibility L R → ∀ J ∈ matrix_factorization_consequence L, ∃ J' ∈ affine_set L J, coordinate_integrality ℝ (F R) J'
def torus_shift_covering : Prop := ∀ D R, construction_data_foundations D R → uniform_bounded_approximation D (F R) ∧ lie_lattice_approximation_property D R (F R) ∧ ∀ M, 0 < M → M ≤ R → bounded_group_generation D M (F R)
def bounded_N_property : Prop := ∀ D R, construction_data_foundations D R → bounded_truncation_existence (S.C D) (F R)
def number_theoretic_transfer : Prop := ∀ D R, construction_data_foundations D R → alternative_bound_or_subalgebra (S.C D) (F R)
def subspace_reduction : Prop := ∀ D R, construction_data_foundations D R → descent_with_bound (S.C D) (F R)
def trivial_spectrum : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) b, growth_param_conditions b → D.n ≤ b → vanishing_ideal_cone_geometry b (C.ζ 3) → bounded_truncation_existence C b → alternative_bound_or_subalgebra C b → descent_with_bound C b → subalgebra_existence_property C (A 1 b)
def wronskian_divisibility_by_gcd (n b δ e : ℕ) : ℕ := iterated_power_tower_bounded_height_finiteness (n ^ 2 + 60) (δ + e + b)
def property_with_bound : Prop := ∀ D R, construction_data_foundations D R → bounded_zero_count D ((S.C D).θ 3) (F R) (wronskian_divisibility_by_gcd D.n (F R))
def existence_of_bound_fast_growing_bounds_algebraic_2 : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility), ∃ b, bounded_zero_count D (C.θ 3) b (wronskian_divisibility_by_gcd D.n b)
def existence_monotone_bound : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility), ∃ b c, (∀ e, Monotone (c · e)) ∧ bounded_zero_count D (C.θ 3) b c

def bounded_multiplicity_condition_fast_growing_bounds_algebraic (D : flatness_data) {κ : Type} (θ : vec_2 D.n ℝ → κ → ℂ) (K : Set ℂ) (ω : ℝ) (V : Set (vec_2 D.n ℝ)) : Prop :=
  {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (matrix_quadratic_form_bounds.F.G_composition θ) D.is_toric_image_set V W}.Finite ∧ ({W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (matrix_quadratic_form_bounds.F.G_composition θ) D.is_toric_image_set V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (matrix_quadratic_form_bounds.F.G_composition θ) D.is_toric_image_set V W → ∀ c : Fin (matrix_quadratic_form_bounds.F.dim D.X (matrix_quadratic_form_bounds.F.G_composition θ) W + 2) → κ, ∃ (e : ℕ) (P : MvPolynomial _ ℂ),
      (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ complex_structure_matrix K e P ∧ ∀ y ∈ W, eval (θ y ∘ c) P = 0
def main_estimate_fast_growing_bounds_algebraic : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) b c, growth_param_conditions b → D.n ≤ b → C.r 3 ≤ b → vanishing_ideal_cone_geometry b (C.ζ 3) → subalgebra_existence_property C b → bounded_zero_count D (C.θ 3) b c →
  ∀ δ d e K V, 0 < e → graded_finite_generation d K → definable_set_via_polynomials D.X (C.θ 3) K δ V →
    bounded_multiplicity_condition_fast_growing_bounds_algebraic D (C.θ 3) K ((iterated_power_tower_bounded_height_finiteness 3 b * (c (δ + 1) (iterated_power_tower_bounded_height_finiteness 2 b * e) + 1)) ^ 8 * (d : ℝ) ^ (1 / (e : ℝ))) V ∧
    ∀ W, matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (matrix_quadratic_form_bounds.F.G_composition (C.θ 3)) D.is_toric_image_set V W → ∃ U y, D.good_sequence_properties U y ∧ IsLeast {S | D.is_toric_image_set S ∧ W ⊆ S} (orbit_action (D.tag_of 3) (D.shifted_set U y)) ∧
      transfer_structure_congruence.bounded_rational_submodule U ((iterated_power_tower_bounded_height_finiteness 3 b * (c (δ + 1) (iterated_power_tower_bounded_height_finiteness 2 b) + 1) * d) ^ iterated_power_tower_bounded_height_finiteness 2 b)
structure bounded_matrix_structure {D : flatness_data} (C : D.galois_descent_data_approximation_admissibility) (M b : ℕ) : Prop where
  sigma_tendsto_at_top : growth_param_conditions b ∧ D.n ≤ b ∧ growth_parameters M b
  nm : dimension_parameters C 3 b ∧ dimension_parameters C M b
  subring_of_pairs : ∀ γ ∈ D.tag_of 1, complex_invariance b (pair_in_scaled_fiber_product D.X (C.θ M) fun y => C.θ M (H_det_one γ y)) ∧ complex_invariance b (pair_in_scaled_fiber_product D.X (C.θ M) (C.θ 3))
  gen : bounded_group_generation D M b
  cast_to_complex : subalgebra_existence_property C b
def refinement_with_polynomial_bound : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) M b c, bounded_matrix_structure C M b → (∀ e, Monotone (c · e)) → bounded_zero_count D (C.θ 3) b c → ∀ J ∈ matrix_factorization_consequence D.L, D.y₀ ∈ affine_set D.L J →
  ∃ (r : ℕ) (θ : Fin r → dual_basis_structure_galois_valuation_descent D.L J → ℂ), ∃ ζ, cone_data_transcendence_cone_existence D.L J θ M (A 30 b) ζ ∧
    height_bounded_by D.L J θ M ζ (fun δ e => iterated_power_tower_bounded_height_finiteness 9 (c (iterated_power_tower_bounded_height_finiteness 3 (δ + A 30 b)) (A 30 b * e) + δ + e + A 30 b)) (A 30 b)
def divisibility_height_existence : Prop := ∀ (D : flatness_data) M, 0 < M → 3 ∣ M → ∃ (C : D.galois_descent_data_approximation_admissibility) (b : ℕ), bounded_matrix_structure C M b
def conditional_implication_chain_fast_growing_bounds_algebraic : Prop := divisibility_height_existence → refinement_with_polynomial_bound → (existence_monotone_bound → separating_polynomial_property_bounded_degree_variety_conjectures) ∧ (existence_of_bound_fast_growing_bounds_algebraic_2 → solution_encoding_type)
structure density_condition_good_points_density : Prop where
  subring_of_pairs : graded_submodule_family F ∧ ∀ R, growth_param_conditions R → F R ≤ ack 10 R
  nm : uniform_filtration_lift_structure F S
  residual_vector : covering_property_fast_growing_bounds_algebraic F
  red : torus_shift_covering F
  ar : bounded_N_property F S ∧ number_theoretic_transfer F S ∧ subspace_reduction F S
  homogeneous_independent_count_bound : property_with_bound F S
def final_contradiction : Prop := trivial_spectrum → refinement_with_polynomial_bound → ∀ F S, density_condition_good_points_density F S → reduction_axioms

end fast_growing_bounds_algebraic
