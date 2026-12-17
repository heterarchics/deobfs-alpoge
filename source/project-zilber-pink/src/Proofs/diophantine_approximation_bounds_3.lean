import Proofs.bounded_resolution
import Proofs.uniform_growth_lower_bound
import Proofs.transcendence_main_hypotheses
import Proofs.commutator_approximation_props

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix Complex Metric
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up)
open H (product_norm_ratio_sum map_submodule_by_linear character_span_and_polynomial_separation)
open group_action_analytic_solution (chart_data_structure)
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds p_adic_condition)
def positive_definite_diagonalization : Prop := ∀ n R, growth_param_conditions R → n ≤ R → ∀ Q : sq_matrix n ℝ, Q.PosDef → ∃ (P : gl_int n) (χ : Fin n → ℝ), p_adic_condition (1 / A 1 R) ((int_matrix_to_real_matrix_quadratic_form_bounds P.1)ᵀ * Q * int_matrix_to_real_matrix_quadratic_form_bounds P.1) χ
def hat_predicate : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] R, growth_param_conditions R → Fintype.card κ ≤ R → ∀ (Q B P P' : Matrix κ κ ℝ) (Z : Matrix κ κ ℤ) χ (ν : ℝ),
  P * P' = 1 → int_matrix_to_real_matrix_quadratic_form_bounds Z = P' * B * P → p_adic_condition (1 / R) (Pᵀ * Q * P) χ → Q.det ≠ 0 → Bᵀ * Q = Q * B → 0 < ν → (B * B).trace ≤ ν →
    ∀ i j, |(Z i j : ℝ)| ≤ A 1 R * ν
def derivative_growth_bound : Prop := ∀ R (f : ℂ → ℂ) (s : ℝ), growth_param_conditions R → DifferentiableOn ℂ f (ball 0 (1 + 1 / R)) → (∀ q ∈ ball (0 : ℂ) (1 + 1 / R), ‖f q‖ ≤ R * s) →
  s ≤ R * ‖f 1‖ → ∃ ν ≤ R ^ 3, s * ν.factorial ≤ R ^ 5 * ‖iteratedDeriv ν f 0‖
section
variable (D : data_bundle_almost_complex_lattice_automorphic) (R b : ℕ)
def closed_ball_in_X : Set (vec_2 D.n ℝ) := {y ∈ D.X | ‖y‖ ≤ b}
def filter_add_step {E : Type} [Norm E] (y : E) : ℝ := (b * (1 + ‖y‖)) ^ b
def bounded_rational_scaling (α : sq_matrix D.n ℚ) : Prop := D.matroid_isomorphism D α ∧ neighborhood_structure b α
def uniform_boundedness_conditions : Prop := derivation_eval_structure b (· ∈ special_mu_set D.L) ∧ derivation_eval_structure b (· ∈ D.X) ∧ derivation_eval_structure b (uniformly_expressible_family D) ∧ (derivation_eval_structure b fun p : vec_2 D.n ℂ × vec_2 D.n ℝ × vec_2 D.n ℝ => D.structure_morphism_data p.1 p.2.1 p.2.2) ∧
  (derivation_eval_structure b fun p : vec_2 D.n ℝ × vec_2 D.n ℝ × vec_2 D.n ℂ => p.1 ∈ D.X ∧ p.2.1 ∈ D.X ∧ p.2.2 = D.co p.1 p.2.1) ∧
  (derivation_eval_structure b fun p : sq_matrix D.n ℂ × vec_2 D.n ℝ × ℂ => p.2.1 ∈ D.X ∧ p.2.2 = D.twisted_determinant p.1 p.2.1) ∧ derivation_eval_structure b fun p : vec_2 D.n ℝ × ℝ => p.1 ∈ D.X ∧ p.2 = inner_product_of_Z_up D p.1
def finite_minimizer_set : Prop := {z ∈ special_mu_set D.L | N.coefficient_true_branch D z = N.coefficient_true_branch D D.y₀}.ncard ≤ b
def approximation_and_separation : Prop := (∀ y ∈ D.X, ∃ P, D.approximable_by_witness P (1 / b) y) ∧ D.approximable_by_witness 1 (1 / b) D.y₀ ∧
  (∀ P P' y, D.approximable_by_witness P (1 / R) y → D.approximable_by_witness P' (1 / R) y → pure_shimura_bounds_composite_structure b (P⁻¹ * P')) ∧ ∀ M, 0 < M → M ≤ R → ∃ f : gl_int D.n → Fin b,
    ∀ P P' y y', D.approximable_by_witness P (1 / R) y → D.approximable_by_witness P' (1 / R) y' → f P = f P' → P' * P⁻¹ ∈ D.tag_of M
def bounded_inner_product_and_group : Prop := (∀ y ∈ D.X, ‖y‖ * inner_product_of_Z_up D y ≤ b ∧ 1 ≤ filter_add_step b y * inner_product_of_Z_up D y ∧ ‖D.co D.y₀ y‖ ≤ b) ∧
  ∀ g, uniformly_expressible_family D g → ∀ i j, |g i j| ≤ b * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ b * (1 + ‖g *ᵥ D.y₀‖)
def positive_definite_and_nilpotent_bounds : Prop := (∀ y ∈ D.X, (∀ x, ‖x‖ ^ 2 ≤ b * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.real_quadratic_operator y *ᵥ x)) ∧ (∀ i j, |D.real_quadratic_operator y i j| ≤ b * (1 + ‖y‖) ^ 2) ∧
  ∀ a, N.is_good_transform D a → ∀ i j, |a i j| ≤ b * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖))) ∧ ‖D.y₀‖ ≤ b ∧
    ∀ x : vec_2 D.n ℝ, ad D.L ℝ x ^ 3 = 0 → ‖x‖ ≤ b * ‖D.pm D.y₀ *ᵥ unit_conjugate x‖
def matrix_inverse_data (c : chart_data_structure D) : Prop := coordinate_integrality ℂ b c.B ∧ (∀ v (ρ : ℝ), 1 ≤ ρ → ball v ρ⁻¹ ⊆ c.Ω → ‖c.pt v‖ ≤ (b * ρ) ^ b) ∧ ∀ y ∈ D.X, ‖c.cd y‖ ≤ b ∧ (∀ v ∈ closedBall (c.cd y) (filter_add_step b y)⁻¹, v ∈ c.Ω ∧
  ‖c.pt v - y‖ ≤ filter_add_step b y * ‖v - c.cd y‖) ∧ ∀ x ∈ D.X, ‖c.cd x - c.cd y‖ ≤ filter_add_step b y * ‖x - y‖
def chart_existence_and_uniqueness : Prop := (∃ c, matrix_inverse_data D b c) ∧ ∀ c : chart_data_structure D, coordinate_integrality ℂ R c.B → matrix_inverse_data D b c
def summable_decomposition_bound : Prop := ∃ e ≤ b, ∃ u : D.tag_of 3 → ℝ, Summable u ∧ ∑' γ, u γ ≤ b ∧
  ∀ y ∈ D.X, ∀ γ : D.tag_of 3, inner_product_of_Z_up D (multiplicative_action_instance γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
def analytic_equivalence_bound_diophantine_approximation_and_covering : Prop := ∀ (β : ℂ → vec_2 D.n ℝ) z (r : ℝ), Set.MapsTo β (ball z r) D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z r) → ∀ t ∈ ball z r, H.Eqv D ((r / (r - ‖t - z‖)) ^ b) (β z) (β t)
def finite_unit_set_lie_condition : Prop := ∃ 𝒮 : Finset (sq_matrix D.n ℚ), 𝒮.card ≤ b ∧ (∀ P ∈ 𝒮, IsUnit P) ∧ ∀ (p N : ℕ) (a : sq_matrix D.n (filtration_structure_module_map_teichmuller_2.contraction_like_map p)), p.Prime →
  Lie.is_good_transform D.L a → filtration_structure_module_map_teichmuller_2.unit_norm_condition_p_adic_valuation_galois_2 N a → ∃ P ∈ 𝒮, ∃ d α, matrix_degree_bounded.multiplier_structure D D d α ∧ filtration_structure_module_map_teichmuller_2.unit_norm_condition_p_adic_valuation_galois_2 1 (a⁻¹ * filtration_structure_module_map_teichmuller_2.semiconj_map p (α * P))
def trivial_vanishing_point : Prop := ∃ z ∈ closed_ball_in_X D b, coordinate_integrality ℝ b z ∧ D.shift_deriv (D.minimal_sub_object z) = ⊥
def diophantine_approximation_bound_diophantine_approximation_and_covering : Prop := ∃ a ≤ b, 0 < a ∧ ∀ x ∈ closed_ball_in_X D R, ∀ Q : ℕ, 0 < Q → ∀ y ∈ D.X, ‖y - x‖ ≤ 1 / a →
  ∃ α, bounded_rational_scaling D ((b * Q) ^ b) α ∧ ‖y - map_submodule_by_linear D α x‖ ≤ 1 / Q
variable {D}
structure algebraic_element (a : D.cone_data_approximation_admissibility) : Prop where
  N : ∀ j i, |a.N j i| ≤ b
  K : ∃ ρ ≤ b, a.K = closed_ball_in_X D ρ
  to_onnf_abbrev : ∃ π : Fin 5 → sq_matrix D.n ℚ, (∀ i, neighborhood_structure b (π i)) ∧ (∀ j, π 4 *ᵥ cast_vec_int_to_rat (a.N j) = cast_vec_int_to_rat (a.N j)) ∧ ∑ i, π i = 1 ∧
    (∀ i j, π i * π j = if i = j then π i else 0) ∧ ∀ s : ℚ, 0 < s → D.matroid_isomorphism D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i)
structure differential_matrix_data (a : D.cone_data_approximation_admissibility) : Prop where
  tr : ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -(1 / b : ℝ) ≤ (z j).im) → ∃ y, D.structure_morphism_data (a.cone_vector z) x y ∧ ‖y‖ ≤ filter_add_step b z ∧
    ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x‖ ≤ filter_add_step b z ∧ 1 ≤ filter_add_step b z * ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x‖
  ht : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.structure_morphism_data (a.cone_vector fun j => I * t j) x y → ‖y‖ ≤ b * (1 + ‖t‖) ∧ ‖t‖ ≤ b * (1 + ‖y‖)
  sys : ∀ y ∈ D.X, ∀ γ, preserves_structure D.L D.y₀ γ → multiplicative_action_instance γ y ∈ a.set → ‖multiplicative_action_instance γ y‖ ≤ b * (1 + ‖y‖)
  is_rat_of : ∃ α, bounded_rational_scaling D b α ∧ ∀ y ∈ a.set, ‖map_submodule_by_linear D α y‖ ≤ b + ‖y‖ / R
  sh : ∀ ν : Fin a.m → ℚ, (∀ j, vanishing_ideal_cone_geometry R (ν j)) → ∃ α, bounded_rational_scaling D b α ∧ ∀ z x y, D.structure_morphism_data (a.cone_vector z) x y → D.structure_morphism_data (a.cone_vector fun j => z j + ν j) x (map_submodule_by_linear D α y)
variable (D)
def every_point_covered : Prop := ∀ y, divisibility_structure D R y → ∃ a : D.cone_data_approximation_admissibility, algebraic_element b a ∧ y ∈ a.set
def norm_controlled_by_flow : Prop := ∀ y, divisibility_structure D R y → ∀ γ, preserves_structure D.L D.y₀ γ → ‖y‖ ≤ b * (1 + ‖multiplicative_action_instance γ y‖)
def flow_image_covered : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.tag_of 3, ∃ a : D.cone_data_approximation_admissibility, algebraic_element b a ∧ multiplicative_action_instance γ y ∈ a.set
def implies_good_cover : Prop := ∀ a : D.cone_data_approximation_admissibility, algebraic_element R a → differential_matrix_data R b a
def bounded_function_growth : Prop := ∀ k f (s : ℝ), D.symplectic_change_of_basis 3 k f → (∀ y ∈ closed_ball_in_X D b, ‖f y‖ ≤ s) → ∀ y ∈ D.X, ‖f y‖ ≤ s * filter_add_step b y ^ (k + 1)
def perturbation_function_bound : Prop := ∀ k ≤ R, ∀ f (s : ℝ), D.symplectic_change_of_basis 3 k f → ∀ x ∈ closed_ball_in_X D R,
  (∀ α, bounded_rational_scaling D b α → ‖map_submodule_by_linear D α x - x‖ ≤ 1 / R → ‖f (map_submodule_by_linear D α x)‖ ≤ s) → ∀ y ∈ D.X, ‖f y‖ ≤ s * filter_add_step b y
def exponential_lower_bound_diophantine_approximation_and_covering : Prop := ∀ k ≤ R, ∀ f (s : ℝ) (a : D.cone_data_approximation_admissibility), algebraic_element R a → D.symplectic_change_of_basis 3 k f → (∀ y ∈ D.X, ‖f y‖ ≤ s * filter_add_step R y) → ∀ x ∈ a.K, s ≤ R * ‖f x‖ →
  ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.structure_morphism_data (a.cone_vector fun j => I * t j) x y →
    ∃ α, bounded_rational_scaling D b α ∧ s * Real.exp (-(b * (1 + ‖y‖))) ≤ ‖f (map_submodule_by_linear D α y)‖
variable {D} (C : D.galois_descent_data_approximation_admissibility)
abbrev finset_product_norm_ratio : vec_2 D.n ℝ → ℝ := product_norm_ratio_sum D (C.θ 3) (C.𝒯 3)
def homogeneous_poly_bound_diophantine_approximation_and_covering : Prop := ∀ j ≤ R, ∀ (P : MvPolynomial (Fin (C.r 3)) ℂ) (s : ℝ), P.IsHomogeneous j →
  (∀ y ∈ closed_ball_in_X D b, ‖P.eval (C.θ 3 y)‖ ≤ s) → ∀ x ∈ closed_ball_in_X D R, ∀ y ∈ D.X, ‖P.eval (C.θ 3 y)‖ * ‖C.θ 3 x‖ ^ j ≤ b * s * ‖C.θ 3 y‖ ^ j
def weighted_norm_inequality : Prop := ∀ α, bounded_rational_scaling D R α → ∀ k ≤ R, galois_descent_framework.cartan_matrix_condition 3 k (C.θ 3) → ∀ y ∈ D.X,
  ‖C.θ 3 (map_submodule_by_linear D α y)‖ ^ 2 * inner_product_of_Z_up D (map_submodule_by_linear D α y) ^ k ≤ b * (‖C.θ 3 y‖ ^ 2 * inner_product_of_Z_up D y ^ k)
def weight_power_inequality : Prop := ∀ α, bounded_rational_scaling D R α → ∀ y ∈ D.X, (finset_product_norm_ratio C (map_submodule_by_linear D α y) / b) ^ b ≤ finset_product_norm_ratio C y
def coordinate_norm_bounds : Prop := ∀ y ∈ D.X, ‖C.θ 3 y‖ ≤ filter_add_step b y ∧ 1 ≤ filter_add_step b y * ‖C.θ 3 y‖
def weight_exponential_decay : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.tag_of 3, ∃ a : D.cone_data_approximation_admissibility, algebraic_element b a ∧ multiplicative_action_instance γ y ∈ a.set ∧ finset_product_norm_ratio C y ≤ b * Real.exp (-(‖multiplicative_action_instance γ y‖ / b))
def weight_exponential_lower_bound : Prop := ∀ y ∈ D.X, Real.exp (-(b * (1 + ‖y‖))) ≤ finset_product_norm_ratio C y
def jacobian_determinant_bound_diophantine_approximation_and_covering : Prop := ∀ c : chart_data_structure D, coordinate_integrality ℂ R c.B → ∀ x ∈ closed_ball_in_X D R, ∀ t i₀, uniformly_expressible_family D t → (∀ i, ‖matrix_quadratic_form_bounds.F.proportional_entries_from (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1) → C.θ 3 (t *ᵥ x) i₀ ≠ 0 →
  ∃ I : Fin c.N → _, (finset_product_norm_ratio C (t *ᵥ x) / b) ^ b ≤ ‖(fderiv ℂ (fun v => matrix_quadratic_form_bounds.F.proportional_entries_from (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (c.cd x)).det‖
def exp_decay_bound_diophantine_approximation_and_covering : Prop := ∀ y ∈ D.X, ∀ Y : ℝ, 0 ≤ Y → Real.exp (-Y) ≤ finset_product_norm_ratio C y → ∃ γ ∈ D.tag_of 3, ‖multiplicative_action_instance γ y‖ ≤ b * (1 + Y)
def weighted_product_bound_diophantine_approximation_and_covering : Prop := ∀ k, (∀ i, D.symplectic_change_of_basis 3 k (C.θ 3 · i)) → ∀ y ∈ D.X, ∃ γ ∈ D.tag_of 3,
  finset_product_norm_ratio C y * ((1 + ‖multiplicative_action_instance γ y‖) * (1 + ‖C.θ 3 y‖ ^ 2 * inner_product_of_Z_up D y ^ k)) ^ R ≤ b
def weight_comparison_diophantine_approximation_and_covering : Prop := ∃ q ≤ b, 0 < q ∧ ∀ m ≤ R, ∀ y ∈ D.X, ∃ α, character_span_and_polynomial_separation D q α ∧ finset_product_norm_ratio C y ≤ b * finset_product_norm_ratio C (map_submodule_by_linear D α y) ^ m
def analytic_chart_bound : Prop := ∀ c : chart_data_structure D, coordinate_integrality ℂ R c.B → ∀ x ∈ closed_ball_in_X D R, ∀ t r, uniformly_expressible_family D t → r = (finset_product_norm_ratio C (t *ᵥ x) / b) ^ b →
  ∃ (i₀ : _) (I : Fin c.N → _), r ≤ 1 ∧ (∀ i, ‖matrix_quadratic_form_bounds.F.proportional_entries_from (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1) ∧
    AnalyticOnNhd ℂ (fun v => matrix_quadratic_form_bounds.F.proportional_entries_from (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (ball (c.cd x) r) ∧
    (∀ v ∈ ball (c.cd x) r, v ∈ c.Ω ∧ C.θ 3 (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖matrix_quadratic_form_bounds.F.proportional_entries_from (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
    r ≤ ‖(fderiv ℂ (fun v => matrix_quadratic_form_bounds.F.proportional_entries_from (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (c.cd x)).det‖
end
variable (F : ℕ → ℕ) (S : zeta_measure_structure)
def uniform_property_wrapper (P : data_bundle_almost_complex_lattice_automorphic → ℕ → ℕ → Prop) : Prop := ∀ D R b, bounded_integral_element_bounded_integrality D R → F R ≤ b → P D R b
def simplified_uniform_bound (P : ∀ {D : data_bundle_almost_complex_lattice_automorphic}, ℕ → ℕ → D.galois_descent_data_approximation_admissibility → Prop) : Prop := uniform_property_wrapper F fun D R b => P R b (S.C D)
def uniform_property := uniform_property_wrapper F fun D _ => uniform_boundedness_conditions D
def dedekind_zeta_nonvanishing := uniform_property_wrapper F fun D _ => finite_minimizer_set D
def determinant_action_invariance := uniform_property_wrapper F approximation_and_separation
def prop_holds_diophantine_approximation_and_covering_5 := uniform_property_wrapper F fun D _ => positive_definite_and_nilpotent_bounds D
def finite_rel_sublattice := uniform_property_wrapper F fun D R b => lie_lattice_approximation_property D R b
def prop_holds_diophantine_approximation_and_covering_7 := uniform_property_wrapper F every_point_covered
def prop_holds_diophantine_approximation_and_covering_8 := uniform_property_wrapper F norm_controlled_by_flow
def image_density_property := uniform_property_wrapper F fun D _ => bounded_inner_product_and_group D
def domain_topology_conditions := uniform_property_wrapper F chart_existence_and_uniqueness
def prop_holds_diophantine_approximation_and_covering_11 := uniform_property_wrapper F fun D _ => summable_decomposition_bound D
def analytic_equivalence_bound_instance := uniform_property_wrapper F fun D _ => analytic_equivalence_bound_diophantine_approximation_and_covering D
def determinant_bounded_with_finite_unit_set_lie := uniform_property_wrapper F fun D _ => finite_unit_set_lie_condition D
def matrix_entrywise_bounded_analytic := uniform_property_wrapper F fun D _ => trivial_vanishing_point D
def matrix_step_filtration_foundations := uniform_property_wrapper F diophantine_approximation_bound_diophantine_approximation_and_covering
def automorphic_form_factorization := uniform_property_wrapper F fun D _ => flow_image_covered D
def galois_descent_framework := uniform_property_wrapper F implies_good_cover
def step_two_norm_bound := uniform_property_wrapper F fun D _ => bounded_function_growth D
def vanishing_on_orbit_implies_zero := uniform_property_wrapper F perturbation_function_bound
def def_conjecture_hypothesis_coercions_4 := uniform_property_wrapper F exponential_lower_bound_diophantine_approximation_and_covering
def composition_compatibility := simplified_uniform_bound F S homogeneous_poly_bound_diophantine_approximation_and_covering
def tensor_extension_with_matrix_compatibility := simplified_uniform_bound F S weighted_norm_inequality
def specialized_shifted_monomial_map := simplified_uniform_bound F S weight_power_inequality
def frame_determinant_bounded := simplified_uniform_bound F S fun _ => coordinate_norm_bounds
def ultrafilter_limit_structure_probabilistic_independence_bounds_3 := simplified_uniform_bound F S fun _ => weight_exponential_decay
def shifted_family := simplified_uniform_bound F S fun _ => weight_exponential_lower_bound
def transfer_data_property := simplified_uniform_bound F S jacobian_determinant_bound_diophantine_approximation_and_covering
def trivial_function_construction := simplified_uniform_bound F S fun _ => exp_decay_bound_diophantine_approximation_and_covering
def polynomial_growth_in_theta := simplified_uniform_bound F S weighted_product_bound_diophantine_approximation_and_covering
def iterative_auxiliary_existence := simplified_uniform_bound F S weight_comparison_diophantine_approximation_and_covering
def local_analytic_chart_bound := simplified_uniform_bound F S analytic_chart_bound
theorem uniform_property_wrapper.up {F F' P} (h : uniform_property_wrapper F P) (l : ∀ R, F R ≤ F' R) : uniform_property_wrapper F' P := fun D R b s k => h D R b s ((l R).trans k)

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering
