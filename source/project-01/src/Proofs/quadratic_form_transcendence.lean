import Proofs.quadratic_form_admissibility
import Proofs.dynamical_height_existence
import Proofs.complex_analytic_geometry

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.V
open MvPolynomial Filter Topology Classical special_subvariety_dynamical_conjectures analytic_box_measure_dynamics.A
open Function (Bijective)
open Complex (exp)
open Module (finrank)

def quadratic_form_axioms : Prop := ∀ g (q : (Fin g → ℂ) → ℝ), gowers_sphere_energy_bounds q → (∀ q' (c c' : ℝ), gowers_sphere_energy_bounds q' → gowers_sphere_energy_bounds fun z => q z + c * q' z + c') ∧ Continuous q ∧
  (∀ φ : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ, gowers_sphere_energy_bounds (q ∘ φ)) ∧ (∀ (s : ℝ) v, quadratic_defect q (s • v) = s ^ 2 * quadratic_defect q v) ∧ (∀ b : indexing_structure g, (∀ l z, q (z + b l) = q z) → ∀ z, q z = q 0) ∧
  ∀ z v, ∃ a c : ℝ, ∀ s : ℝ, q (z + s • v) = q z + s * a + s ^ 2 * c
def exponential_sum_property : Prop := ∀ g b β, ∀ η ∈ relation_data_fast_growing_bounds_algebraic (g := g) b β, η ≠ 0 → ∃ q, gowers_sphere_energy_bounds q ∧ (∀ l z, q (z + b l) = q z + (β l z).re) ∧ (∀ v, 0 ≤ quadratic_defect q v) ∧
  ∀ v, quadratic_defect q v = 0 → ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] ℂ) (c : ℂ), (∀ η' ∈ relation_data_fast_growing_bounds_algebraic b β, ∀ z (s : ℂ), η' (z + s • v) = exp (s * a z + c * s ^ 2) * η' z) ∧
    ∀ z (s : ℂ), (s * a z + c * s ^ 2).re = q (z + s • v) - q z
theorem exponential_sum_implies_main (h : exponential_sum_property) : quadratic_approximation_from_automorphic := fun g b β η m n => (h g b β η m n).imp fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, fun v e => (d v e).imp fun _ => .imp fun _ => And.left⟩
def log_norm_quadratic_degeneracy : Prop := ∀ g b β, ∀ η ∈ relation_data_fast_growing_bounds_algebraic (g := g) b β, (∀ z, η z ≠ 0) → gowers_sphere_energy_bounds (fun z => Real.log ‖η z‖) ∧ ∀ v, quadratic_defect (fun z => Real.log ‖η z‖) v = 0
def iterate_property_transfer : Prop := alg_closed_field_property fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (h : E → ι → ℂ) (Q : Polynomial (place_type_measure_minkowski_constructions ι)) (W : ℕ → E → ℂ), Differentiable ℂ h → (∀ i, Differentiable ℂ (W i)) →
  (∃ x, Q.map (eval (h x)) ≠ 0) → (∀ i x, Q.eval₂ (eval (h x)) (W i x) = 0) → ∃ i i', i < i' ∧ W i = W i'
def matrix_entry_size_bound {t : ℕ} (n : ℕ) (s : Fin t → ℂ) : Prop := ∀ j, exp (n * s j) = 1

section hom
variable {M D : ℕ} {θ : rigid_polynomial_system ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : abelian_function_data θ B)
abbrev V := Fin H.g → ℂ
abbrev U := Fin H.t → ℂ
def polynomial_growth (l : V H) (a : V H → U H) : Prop := ∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z) = c • H.Φ (z, u)
def monomial_product_eval_multilinear_expansion_and_weighted_bounds (l : V H) (a : V H → U H) (b : V H → ℂ) : Prop := ∀ z u, H.Φ (z + l, u + a z) = exp (b z) • H.Φ (z, u)
def structure_sigma_decomposition_and_lattice (p : V H × U H) : Prop := ∀ᶠ p' in 𝓝 p, (∃ c : ℂ, H.Φ p' = c • H.Φ p) → p' = p
def ring_hom_approx (p : V H × U H) : V H × U H := (H.φ p.1, (D : ℂ) • p.2)
def extended_phi (p : V H × (Option (Fin H.t) → ℂ)) : Fin (M + 1) → ℂ := exp (p.2 none) • H.Φ (p.1, p.2 ∘ some)
def chi_extended (i : Fin (M + 1)) (o : Option (Fin H.t)) : ℤ := o.elim 1 (H.χ i)
def poly_roots_set (z : V H) : Prop := ∃ n : ℕ, 0 < n ∧ n • z ∈ lattice_span H
variable (q : V H → ℝ) (κ : V H → Fin H.t → ℝ)
def adjusted_quadratic_form (i : Fin (M + 1)) (z : V H) : ℝ := q z - ∑ j, H.χ i j * κ z j
def trivial_type_class : Prop := gowers_sphere_energy_bounds q ∧ (∀ j, gowers_sphere_energy_bounds (κ · j)) ∧ (∀ l ∈ lattice_span H, ∀ (a : V H →ᵃ[ℂ] U H) (b : V H →ᵃ[ℂ] ℂ), monomial_product_eval_multilinear_expansion_and_weighted_bounds H l a b → ∀ z, q (z + l) = q z + (b z).re ∧ ∀ j, κ (z + l) j = κ z j + (a z j).re) ∧
  (∀ i, H.ϑ i ≠ 0 → ∀ v, 0 ≤ quadratic_defect (adjusted_quadratic_form H q κ i) v) ∧ ∀ v ≠ 0, ∃ i, H.ϑ i ≠ 0 ∧ 0 < quadratic_defect (adjusted_quadratic_form H q κ i) v
def tau_le_W : Prop := trivial_type_class H q κ ∧ (∀ z, κ (H.φ z) = (D : ℝ) • κ z) ∧ (∀ v, quadratic_defect q (H.φ v) = D * quadratic_defect q v) ∧
  ∀ z u, ∃ c : ℂ, θ.primrec_fst_of_tuple (H.Φ (z, u)) = c • H.Φ (ring_hom_approx H (z, u)) ∧ ‖c‖ = Real.exp (D * q z - q (H.φ z))
variable (S : Set (Fin (M + 1) → ℂ)) (p₀ : V H × U H) (L : Submodule ℂ (V H × U H))
def complex_analytic_structure : Prop := H.Φ p₀ ∈ θ.card_bound_diophantine_height_inequalities ∧ smooth_proper_scheme_over_field S ∧ (∀ v ∈ L, H.Φ (p₀ + v) ∈ S) ∧ is_dense_in {x | ∃ v ∈ L, ∃ c : ℂ, x = c • H.Φ (p₀ + v)} S ∧ dim S = finrank ℂ L + 1
def lattice_splitting_condition (L' : Submodule ℂ (V H)) (σ : V H →ₗ[ℂ] U H) {r : ℕ} (N : ℕ) (n m : Fin r → Fin H.t → ℤ) : Prop := 0 < N ∧ (∀ k k', ∑ j, n k j * m k' j = if k = k' then (N : ℤ) else 0) ∧
  (∀ z u, (z, u) ∈ L ↔ z ∈ L' ∧ ∀ k, ∑ j, n k j * (u - σ z) j = 0) ∧ finrank ℂ L + r = finrank ℂ L' + H.t
end hom

def hull_expansion_property : Prop := ∀ M (T : Set (Fin (M + 1) → ℂ)), zero_locus_homogeneous_zero_locus T = isometry_structure {x | ∃ y ∈ T, ∃ c : ℂ, x = exp c • y} \ {0} ∧ ∀ S, smooth_proper_scheme_over_field S → T ⊆ S → zero_locus_homogeneous_zero_locus T ⊆ S
def master_hypothesis : Prop := algebraic_relation_preserved fun {_ _ θ B} H => valuation_dominance_structure H.basis (chi_extended H) (extended_phi H) ∧ Set.range (extended_phi H) = {x | ∃ p, ∃ c : ℂ, c ≠ 0 ∧ x = c • H.Φ p} ∧ isometry_structure (Set.range (extended_phi H)) = insert 0 B ∧
  dim (Set.range (extended_phi H)) = H.g + H.t + 1 ∧ Differentiable ℂ H.Φ ∧ (∀ p, H.Φ p ≠ 0) ∧ (∀ l ∈ lattice_span H, H.φ l ∈ lattice_span H ∧ ∃ (a : V H →ᵃ[ℂ] U H) (b : V H →ᵃ[ℂ] ℂ), monomial_product_eval_multilinear_expansion_and_weighted_bounds H l a b) ∧
  (∀ s, matrix_entry_size_bound 1 s → monomial_product_eval_multilinear_expansion_and_weighted_bounds H 0 (fun _ => s) 0) ∧ (∀ k p, ∃ c : ℂ, c ≠ 0 ∧ θ.primrec_fst_of_tuple^[k] (H.Φ p) = c • H.Φ ((ring_hom_approx H)^[k] p)) ∧ ∀ x ∈ θ.card_bound_diophantine_height_inequalities, ∀ c : ℂ, c • x ∈ θ.card_bound_diophantine_height_inequalities
def nondegeneracy_hypothesis : Prop := algebraic_relation_preserved fun H => (∃ p₀, (∀ᶠ p in 𝓝 p₀, structure_sigma_decomposition_and_lattice H p) ∧ ∀ v (c : ℂ), fderiv ℂ H.Φ p₀ v = c • H.Φ p₀ → v = 0) ∧
  (∀ (w : U H) (c : ℂ), (∀ i, H.ϑ i ≠ 0 → ∑ j, H.χ i j * w j = c) → w = 0) ∧ Bijective H.φ ∧ Dense {z | ∀ i, H.ϑ i ≠ 0 → H.ϑ i z ≠ 0}
def main_hypotheses_bundle_implies_master : Prop := holomorphic_analysis_properties → range_dim_bounded_by_derivative_rank → homogeneous_bind_integrality_and_local_scaling → master_hypothesis → nondegeneracy_hypothesis
def maximality_from_non_relation : Prop := algebraic_relation_preserved fun {_ D _ _} H => ∃ N > 0, ∀ l ∈ lattice_span H, ∀ a : V H →ᵃ[ℂ] U H, polynomial_growth H l a → (∃ b : V H →ᵃ[ℂ] ℂ, monomial_product_eval_multilinear_expansion_and_weighted_bounds H l a b) ∧
  (∀ a' : V H →ᵃ[ℂ] U H, polynomial_growth H l a' → ∃ s, matrix_entry_size_bound N s ∧ ∀ z, a' z = a z + s) ∧ ∃ a' : V H →ᵃ[ℂ] U H, polynomial_growth H (H.φ l) a' ∧ ∀ z, a' (H.φ z) = (D : ℂ) • a z
def existence_implication : Prop := master_hypothesis → nondegeneracy_hypothesis → maximality_from_non_relation
def existence_of_quasi_parameters_via_trivial_type : Prop := algebraic_relation_preserved fun H => ∃ q κ, trivial_type_class H q κ
def quasi_parameters_implication : Prop := quadratic_form_axioms → exponential_sum_property → master_hypothesis → nondegeneracy_hypothesis → existence_of_quasi_parameters_via_trivial_type
def existence_of_nonvanishing_scalar : Prop := algebraic_relation_preserved fun {_ _ θ _} H => ∃ c : V H → ℂ, Differentiable ℂ c ∧ ∀ z, c z ≠ 0 ∧ ∀ u, θ.primrec_fst_of_tuple (H.Φ (z, u)) = c z • H.Φ (ring_hom_approx H (z, u))
def nonvanishing_scalar_implication : Prop := master_hypothesis → nondegeneracy_hypothesis → existence_of_nonvanishing_scalar
def existence_of_second_quasi_parameters_via_tau_bound : Prop := algebraic_relation_preserved fun H => ∃ q κ, tau_le_W H q κ
def second_quasi_parameters_implication : Prop := quadratic_form_axioms → log_norm_quadratic_degeneracy → master_hypothesis → maximality_from_non_relation → existence_of_quasi_parameters_via_trivial_type → existence_of_nonvanishing_scalar → existence_of_second_quasi_parameters_via_tau_bound
def density_and_triviality_conditions : Prop := algebraic_relation_preserved fun {_ D _ _} H => (∀ X : Set (V H), X.Nonempty → (∀ z ∈ X, ∀ l ∈ lattice_span H, z + l ∈ X) → (∀ z, H.φ z ∈ X → z ∈ X) → Dense X) ∧
  (∀ m > 0, ∀ z, H.φ^[m] z = z → z = 0) ∧ ∀ z, H.φ z = (D : ℂ) • z → z = 0
def density_conditions_implication : Prop := quadratic_form_axioms → nondegeneracy_hypothesis → existence_of_second_quasi_parameters_via_tau_bound → density_and_triviality_conditions
def conjecture_hypothesis_coercions : Prop := algebraic_relation_preserved fun H => (∀ z (w : Fin H.t → ℝ) i, H.ϑ i ≠ 0 → ∃ i', H.ϑ i' z ≠ 0 ∧ ∑ j, H.χ i j * w j ≤ ∑ j, H.χ i' j * w j) ∧ ∀ p, bounded_by_m (chi_extended H) (extended_phi H) (H.Φ p)
def master_hypotheses_imply_linear_form_bound : Prop := dynamical_height_existence → master_hypothesis → nondegeneracy_hypothesis → existence_of_nonvanishing_scalar → density_and_triviality_conditions → conjecture_hypothesis_coercions
def final_implication_chain_to_base_existence : Prop := dynamical_height_existence → quadratic_form_axioms → master_hypothesis → nondegeneracy_hypothesis → existence_of_second_quasi_parameters_via_tau_bound → conjecture_hypothesis_coercions → admits_quadratic_bound
def fixed_field_degree_bound : Prop := algebraic_relation_preserved fun H => ∀ p, structure_sigma_decomposition_and_lattice H p
def universal_property_implication_chain : Prop := homogeneous_bind_integrality_and_local_scaling → master_hypothesis → nondegeneracy_hypothesis → density_and_triviality_conditions → fixed_field_degree_bound
def extended_hypothesis_chain_to_cocycle_conclusion : Prop := hull_expansion_property → dimension_properties → local_injectivity_implies_fderiv_injective → main_boundedness_statement → dimension_and_dependence_axioms → master_hypothesis → fixed_field_degree_bound → transcendence_rank_axioms
def level_set_finite_covering_by_linear_translates : Prop := algebraic_relation_preserved fun H => ∀ p₀, ∃ F : Set (V H × U H), F.Finite ∧ ∀ z u (c : ℂ), H.Φ (z, u) = c • H.Φ p₀ →
  ∃ l ∈ lattice_span H, ∃ a : V H →ᵃ[ℂ] U H, polynomial_growth H l a ∧ (z + l, u + a z) ∈ F
def master_hypotheses_imply_finite_covering : Prop := closure_range_compactness_condition → master_hypothesis → conjecture_hypothesis_coercions → fixed_field_degree_bound → level_set_finite_covering_by_linear_translates
def bilinear_cocycle_data_existence : Prop := algebraic_relation_preserved fun H => ∃ (β : V H →ₗ[ℝ] V H →ₗ[ℝ] U H) (ℓ : V H →ₗ[ℝ] U H) (A : V H →ₗ[ℝ] V H →ₗ[ℂ] U H), ∀ l ∈ lattice_span H,
  polynomial_growth H l (fun z => A l z + (β l l + ℓ l)) ∧ ∀ l' ∈ lattice_span H, polynomial_growth H 0 fun _ => β l l' + β l' l - A l l'
def master_hypotheses_imply_cocycle_data : Prop := master_hypothesis → bilinear_cocycle_data_existence
def correction_map_existence_with_approximation : Prop := algebraic_relation_preserved fun {_ D _ _} H => ∃ α : V H → U H, (∀ j, gowers_sphere_energy_bounds (fun z => (α z j).re) ∧ gowers_sphere_energy_bounds fun z => (α z j).im) ∧ α 0 = 0 ∧
  (∀ l ∈ lattice_span H, ∃ a : V H →ₗ[ℂ] U H, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z + α l) = c • H.Φ (z, u)) ∧
    (∀ j, IsOfFinOrder (exp ((α l - α (-l)) j))) ∧ ∀ l' ∈ lattice_span H, ∀ j, IsOfFinOrder (exp ((α (l + l') - α l - α l' - a l') j))) ∧
  ∀ n > 0, ∃ N > 0, ∀ z, n • z ∈ lattice_span H → matrix_entry_size_bound N (α (H.φ z) - (D : ℂ) • α z) ∧ ∀ l ∈ lattice_span H, ∀ a : V H →ᵃ[ℂ] U H, polynomial_growth H l a → matrix_entry_size_bound N (α (z + l) - α z - a z)
def hypotheses_imply_correction_map_existence : Prop := lattice_scaling_existence_complex_analytic_geometry → master_hypothesis → maximality_from_non_relation → density_and_triviality_conditions → bilinear_cocycle_data_existence → correction_map_existence_with_approximation
def main_theorem_alpha_cocycle_existence : Prop := lattice_scaling_existence_complex_analytic_geometry → master_hypothesis → nondegeneracy_hypothesis → density_and_triviality_conditions → level_set_finite_covering_by_linear_translates → correction_map_existence_with_approximation → existence_of_alpha_cocycle
def lattice_refinement_existence_complex_analytic_geometry : Prop := algebraic_relation_preserved fun H => ∀ S p₀ L, complex_analytic_structure H S p₀ L → ∃ L' σ r N, ∃ n m : Fin r → _, lattice_splitting_condition H L L' σ N n m
def lattice_refinement_under_full_hypotheses : Prop := hull_expansion_property → dimension_properties → submodule_orthogonality_condition → main_technical_condition → master_hypothesis → transcendence_rank_axioms → lattice_refinement_existence_complex_analytic_geometry
def induction_on_iteration_data (P : ∀ {M D : ℕ} {θ : rigid_polynomial_system ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : abelian_function_data θ B), V H × U H → Submodule ℂ (V H × U H) → Submodule ℂ (V H) →
    (V H →ₗ[ℂ] U H) → ∀ {r : ℕ}, (Fin r → Fin H.t → ℤ) → Prop) : Prop :=
  algebraic_relation_preserved fun H => ∀ S p₀ L L' σ r N (n m : Fin r → _), complex_analytic_structure H S p₀ L → lattice_splitting_condition H L L' σ N n m → P H p₀ L L' σ n
def roth_type_height_bounds : Prop := induction_on_iteration_data fun H p₀ _ L' σ _ n => dim (zero_locus_homogeneous_zero_locus ((H.Φ <| p₀ + ·) '' {v | v.1 ∈ L'})) ≤ finrank ℂ L' + H.t + 1 ∧
  ∀ k, vanishing_ideal_cone_geometry (fun x : L' × U H × ℂ => exp x.2.2 • H.Φ (p₀ + (x.1.1, x.2.1))) fun x => exp (∑ j, n k j * (x.2.1 - σ x.1) j)
def dimension_bound_under_full_hypotheses : Prop := hull_expansion_property → dimension_properties → dimension_and_dependence_axioms → master_hypothesis → transcendence_rank_axioms → roth_type_height_bounds
def transcendence_degree_and_diophantine_approximation : Prop := algebraic_relation_preserved fun H => ∀ p₀ (L' : Submodule ℂ (V H)), dim (zero_locus_homogeneous_zero_locus ((H.Φ <| p₀ + ·) '' {v | v.1 ∈ L'})) ≤ finrank ℂ L' + H.t + 1 →
  L'.restrictScalars ℝ ≤ .span ℝ ((L' : Set _) ∩ lattice_span H)
def lattice_span_containment_under_full_hypotheses : Prop := hull_expansion_property → dimension_properties → holomorphic_analysis_properties → homomorphism_height_bound → master_hypothesis → transcendence_rank_axioms → transcendence_degree_and_diophantine_approximation
def weierstrass_height_lattice : Prop := induction_on_iteration_data fun {_ _ θ _} H p₀ L L' _ _ _ => ∀ z ∈ L', poly_roots_set H z → ∃ u, (z, u) ∈ L ∧ ∀ s, ∀ N > 0, matrix_entry_size_bound N s → H.Φ (p₀ + (z, u + s)) ∈ θ.card_bound_diophantine_height_inequalities
def condition_a_implication_chain : Prop := quadratic_form_axioms → iterate_property_transfer → master_hypothesis → existence_of_alpha_cocycle → roth_type_height_bounds → weierstrass_height_lattice
def condition_b_implication_chain : Prop := holomorphic_analysis_properties → master_hypothesis → lattice_refinement_existence_complex_analytic_geometry → roth_type_height_bounds → transcendence_degree_and_diophantine_approximation → weierstrass_height_lattice → rank_preserving_extension
def main_implication_to_good_charts : Prop := dimension_properties → finite_zero_set_witness → range_dim_bounded_by_derivative_rank → dimension_closure_inclusion → stratification_existence
def condition_d_implication_chain : Prop := closure_range_compactness_condition → dimension_closure_inclusion → master_hypothesis → approximation_by_analytic_flow
def condition_e_implication_chain : Prop := axiom_prime_ideal_properties → homogeneous_bind_integrality_and_local_scaling → maximal_separation_property → degree_two_bind_one_identity → generic_periodicity_to_prime_avoidance → nondegenerate_evaluation_property → rank_preserving_extension → dense_image_property

theorem all (prime_ideal_axiom_properties_hold : axiom_prime_ideal_properties) (dom : filter_map_eval_ratio) (bounded_existence_with_order : dynamical_height_existence) (rat : homomorphism_height_bound) (conn : Z.local_chart_construction) (dim : dimension_properties) (identity_thru_open_convex_set : holomorphic_analysis_properties) (fact : holomorphic_analysis_properties → local_injectivity_implies_fderiv_injective) (kernel_rank_uniqueness_from_axioms : holomorphic_analysis_properties → dimension_properties → main_boundedness_statement) (h_all_theorem : holomorphic_analysis_properties → dimension_properties → dimension_and_dependence_axioms)
    (cylinder_indicator : Z.main_inductive_statement_measure_on_varieties) (normalized_domain_open : Z.main_inductive_statement_measure_on_varieties → embedding_continuity) (bound_span : finite_zero_set_witness)
    (primrec_double : polynomial_growth_bound_complex_analytic_geometry) (thm : main_implication_chain_complex_analytic_geometry_2) (analytic_axioms_implies : holomorphic_analysis_properties → injective_extension_condition) (D_orthogonal_to_basis : closure_range_compactness_condition) (cone_zero_set_characterization : main_implication_chain_complex_analytic_geometry_3) (reverse_window_sequence : lattice_scaling_existence_complex_analytic_geometry) (term_lhozir : submodule_orthogonality_condition) (char : main_technical_condition) (h_integrable_f : homogeneous_bind_integrality_and_local_scaling) (core : parametric_bounded_length) (hermitian_norm : every_data_has_dense_range) (gt_implies_trivial_gt : inductive_step_property_height_bounds)
    (second_implication : second_implication_chain_complex_analytic_geometry) (val_of_scaled_column_equals_psi : axiom_prime_ideal_properties → generic_eventual_scalar_iteration) (via_tendsto : main_hypothesis_chain_complex_analytic_geometry) (holomorphic_on_compact_manifold_is_locally_constant : axiom_prime_ideal_properties → parametric_bounded_length → maximal_separation_property) (regular_add_scalar : axiom_prime_ideal_properties → filter_map_eval_ratio → degree_two_bind_one_identity) (auxiliary_prop_b_opaque : height_bound_from_submodule) (endomorphism_subring : height_bound_implies_main_complex_analytic_geometry) (mod_p_ring_hom : quadratic_form_axioms) 
    (existence_of_t_and_pi : quadratic_form_axioms → holomorphic_analysis_properties → exponential_sum_property) (triv : quadratic_form_axioms → exponential_sum_property → log_norm_quadratic_degeneracy) (root : holomorphic_analysis_properties → iterate_property_transfer)
    (zc : hull_expansion_property) (cone : finite_zero_set_witness → dimension_properties → master_hypothesis) (injective_linear_preserves_rank : main_hypotheses_bundle_implies_master) (grp : existence_implication) (weight_nonneg_weighted_summability_and_module_lift : quasi_parameters_implication) (mv_poly_zero_coeff : nonvanishing_scalar_implication) (weight_increment : second_quasi_parameters_implication) (aeval_mul_prod_expansion : density_conditions_implication) (hz : master_hypotheses_imply_linear_form_bound) (h_quad_bound : final_implication_chain_to_base_existence) (field_sum_sq_bound : universal_property_implication_chain) (rk : extended_hypothesis_chain_to_cocycle_conclusion)
    (holds_lie_ideal_dimension_bounds : master_hypotheses_imply_finite_covering) (lift_to_O : master_hypotheses_imply_cocycle_data) (make_model_from_predicate : hypotheses_imply_correction_map_existence) (pre : main_theorem_alpha_cocycle_existence) (counting_bound_for_subgroup_set : lattice_refinement_under_full_hypotheses) (base_modular_form_count_bound : dimension_bound_under_full_hypotheses) (counting_bound_product_set : lattice_span_containment_under_full_hypotheses) (condition_a_chain : condition_a_implication_chain) (bound_card_product_function_space : condition_b_implication_chain) (chart_data_nonempty : main_implication_to_good_charts)
    (h_pair_zmod_function : condition_d_implication_chain) (conv : condition_e_implication_chain) : quadratic_approximation_from_automorphic ∧ admits_quadratic_bound ∧ transcendence_rank_axioms ∧ existence_of_alpha_cocycle ∧ rank_preserving_extension ∧ dense_image_property ∧ stratification_existence ∧ approximation_by_analytic_flow ∧ eventual_degree_j_factorization := by
  have fact := fact identity_thru_open_convex_set
  have h_all_theorem := h_all_theorem identity_thru_open_convex_set dim
  have existence_of_t_and_pi := existence_of_t_and_pi mod_p_ring_hom identity_thru_open_convex_set
  have cone := cone bound_span dim
  have thm := thm dim identity_thru_open_convex_set fact primrec_double
  have cone_zero_set_characterization := cone_zero_set_characterization dim identity_thru_open_convex_set h_all_theorem (normalized_domain_open cylinder_indicator) thm (analytic_axioms_implies identity_thru_open_convex_set) D_orthogonal_to_basis conn
  have injective_linear_preserves_rank := injective_linear_preserves_rank identity_thru_open_convex_set thm h_integrable_f cone
  have grp := grp cone injective_linear_preserves_rank
  have mv_poly_zero_coeff := mv_poly_zero_coeff cone injective_linear_preserves_rank
  have weight_increment := weight_increment mod_p_ring_hom (triv mod_p_ring_hom existence_of_t_and_pi) cone grp (weight_nonneg_weighted_summability_and_module_lift mod_p_ring_hom existence_of_t_and_pi cone injective_linear_preserves_rank) mv_poly_zero_coeff
  have aeval_mul_prod_expansion := aeval_mul_prod_expansion mod_p_ring_hom injective_linear_preserves_rank weight_increment
  have hz := hz bounded_existence_with_order cone injective_linear_preserves_rank mv_poly_zero_coeff aeval_mul_prod_expansion
  have field_sum_sq_bound := field_sum_sq_bound h_integrable_f cone injective_linear_preserves_rank aeval_mul_prod_expansion
  have rk := rk zc dim fact (kernel_rank_uniqueness_from_axioms identity_thru_open_convex_set dim) h_all_theorem cone field_sum_sq_bound
  have pre := pre reverse_window_sequence cone injective_linear_preserves_rank aeval_mul_prod_expansion (holds_lie_ideal_dimension_bounds D_orthogonal_to_basis cone hz field_sum_sq_bound) (make_model_from_predicate reverse_window_sequence cone grp aeval_mul_prod_expansion (lift_to_O cone))
  have base_modular_form_count_bound := base_modular_form_count_bound zc dim h_all_theorem cone rk
  have bound_card_product_function_space := bound_card_product_function_space identity_thru_open_convex_set cone (counting_bound_for_subgroup_set zc dim term_lhozir char cone rk) base_modular_form_count_bound (counting_bound_product_set zc dim identity_thru_open_convex_set rat cone rk) (condition_a_chain mod_p_ring_hom (root identity_thru_open_convex_set) cone pre base_modular_form_count_bound)
  exact ⟨exponential_sum_implies_main existence_of_t_and_pi, h_quad_bound bounded_existence_with_order mod_p_ring_hom cone injective_linear_preserves_rank weight_increment hz, rk, pre, bound_card_product_function_space, 
    conv prime_ideal_axiom_properties_hold h_integrable_f (holomorphic_on_compact_manifold_is_locally_constant prime_ideal_axiom_properties_hold core) (regular_add_scalar prime_ideal_axiom_properties_hold dom) (second_implication prime_ideal_axiom_properties_hold dom hermitian_norm gt_implies_trivial_gt) (via_tendsto prime_ideal_axiom_properties_hold dom core (val_of_scaled_column_equals_psi prime_ideal_axiom_properties_hold)) bound_card_product_function_space, chart_data_nonempty dim bound_span thm cone_zero_set_characterization,
    h_pair_zmod_function D_orthogonal_to_basis cone_zero_set_characterization cone, endomorphism_subring auxiliary_prop_b_opaque⟩
end analytic_box_measure_dynamics.V
