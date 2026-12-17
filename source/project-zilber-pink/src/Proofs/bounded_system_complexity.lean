import Proofs.diophantine_approximation_5
import Proofs.automorphic_transfer_sets
import Proofs.constructible_curve_infimum
import Proofs.reindex_structure_transfer
import Proofs.good_triples_height

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure MvPolynomial
open fast_growing_bounds_algebraic (growth_param_conditions A fast_growing_structure fast_growing_extends_ackermann iterate_99 one_le_pow_2 vanishing_ideal_cone_geometry coordinate_integrality complex_invariance bounded_integral_element_bounded_integrality neighborhood_structure is_constructible_curve divisibility_structure)
open good_triples_height (is_compatible_galois_descent_and_valuation_bounds valuation_matrix_data approximation_structure_probabilistic_independence_bounds parametric_algebraic_dependence modular_family_condition finite_witness_with_height_bound)
open approximation_growth_bounds (definable_set_via_polynomials complex_structure_matrix)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization level_relation filtered_module_data)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions scaling_factor_existence ht normalized_log_discriminant_height_bounds_and_theta_series_approximation p_adic_condition inner_derivation_mod)

section
variable (S : diophantine_approximation_structure_automorphic_transfer_framework)
def differential_matrix_data (b : ℕ) : Prop := Fintype.card S.κ ≤ b ∧ vanishing_ideal_cone_geometry b S.ζ ∧ (∀ T ∈ S.𝒯, T.card ≤ b) ∧ complex_invariance b fun x : S.κ → ℂ => ∃ p ∈ S.X, valid_params_probabilistic_independence_bounds (S.θ p) x
def auxiliary_structure_analytic_functions_and_graded_rings {S S' : diophantine_approximation_structure_automorphic_transfer_framework} (R : S.projection_pair_data S') (b : ℕ) : Prop :=
  complex_invariance b fun z : (S.κ → ℂ) × (S'.κ → ℂ) => ∃ p p', R.R p p' ∧ valid_params_probabilistic_independence_bounds (S.θ p) z.1 ∧ valid_params_probabilistic_independence_bounds (S'.θ p') z.2
def property_holds_on_set (R : ℕ) (Q : ∀ μ, (Fin μ → ℂ) → ℕ → ℝ → S.A → Prop) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ S.κ) ℤ), valuation_matrix_data R 𝒢 →
  ∀ a d (H t : ℝ), ∀ p ∈ approximation_structure_probabilistic_independence_bounds S.X S.θ 𝒢 a, is_compatible_galois_descent_and_valuation_bounds a d H → is_compatible_galois_descent_and_valuation_bounds (Sum.elim a (scaling_factor_existence (S.θ p))) d t → ¬ level_relation S.X S.θ S.sp (approximation_structure_probabilistic_independence_bounds S.X S.θ 𝒢 a) p → Q μ a d H p
def degree_bound_with_exponent (R c : ℕ) : Prop := property_holds_on_set S R fun _ a d H p => is_compatible_galois_descent_and_valuation_bounds (Sum.elim a (scaling_factor_existence (S.θ p))) d ((d + H + 2) ^ c)
def degree_bound_or_galois (R c : ℕ) : Prop := property_holds_on_set S R fun _ a d H p => is_compatible_galois_descent_and_valuation_bounds (Sum.elim a (scaling_factor_existence (S.θ p))) d ((d + H + 2) ^ c) ∨
  ∃ (σ : ℂ ≃+* ℂ) (p' : S.A), (∀ i, σ (a i) = a i) ∧ filtered_module_data S.X S.θ σ p p' ∧ S.Id c p'
def pointwise_degree_bound (c : ℕ) : Prop := ∀ p ∈ S.X, ∀ d (t : ℝ), is_compatible_galois_descent_and_valuation_bounds (scaling_factor_existence (S.θ p)) d t → ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ c ∧ S.bound_predicate (S.sp p) N
def spectral_data_statement (R c : ℕ) : Prop := ∀ e V, 0 < e → e ≤ R → definable_set_via_polynomials S.X S.θ Set.univ R V → ∀ (k N : ℕ) (T : Finset S.A), 1 ≤ N →
  (∀ p ∈ T, p ∈ V ∧ S.sd p = k ∧ ∃ N' ≤ N, S.bound_predicate (S.sp p) N') → (∀ p ∈ T, ∀ q ∈ T, valid_params_probabilistic_independence_bounds (S.θ p) (S.θ q) → p = q) →
  c * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, level_relation S.X S.θ S.sp V p
def cocycle_vanishing (c : ℕ) : Prop := S.bound_predicate S.X c ∧ ∀ N, {Z | S.is_toric_image_set Z ∧ S.bound_predicate Z N}.ncard ≤ (N + 2) ^ c ∧
  ∀ Z, S.is_toric_image_set Z → S.bound_predicate Z N → parametric_algebraic_dependence S.θ (S.good_dim Z) ((N + 2) ^ c) Z
def inductive_fibration_condition (F : ℕ → ℕ) (R : ℕ) : Prop := ∃ (J : Type) (S' : J → diophantine_approximation_structure_automorphic_transfer_framework) (respects_quadratic_scaling : ∀ j, S.projection_pair_data (S' j)) (G : ∀ j, S.A → (S' j).A → Prop) (n z : J → ℕ),
  (∀ p ∈ S.X, ∃ j p', z j ≤ R ∧ G j p p') ∧ ∀ j, n j ≤ R ∧ differential_matrix_data (S' j) (z j) ∧ auxiliary_structure_analytic_functions_and_graded_rings (respects_quadratic_scaling j) (z j) ∧ (∀ R' ≥ z j, degree_bound_or_galois (S' j) R' (F R')) ∧
    (∀ p p', G j p p' → (respects_quadratic_scaling j).R p p' ∧ (S' j).sd p' + (respects_quadratic_scaling j).lam ≤ S.sd p) ∧
    (∀ σ : ℂ ≃+* ℂ, (∀ x, vanishing_ideal_cone_geometry (z j) x → σ x = x) → ∀ p p' p₁ p₁', G j p p' → filtered_module_data S.X S.θ σ p p₁ → filtered_module_data (S' j).X (S' j).θ σ p' p₁' → G j p₁ p₁') ∧
    ∀ c ≥ z j, ∀ p p', G j p p' → (S' j).Id c p' → ∃ j' p'', n j < n j' ∧ z j' ≤ F c ∧ G j' p p''
end
def embedding_existence_property : Prop := ∀ F S R, fast_growing_structure F → growth_param_conditions R → differential_matrix_data S R → inductive_fibration_condition S F R → degree_bound_with_exponent S R (one_le_pow_2 (iterate_99 F) R)
def auxiliary_growth_bound_statement : Prop := ∀ F S R c, fast_growing_structure F → growth_param_conditions R → R ≤ c → differential_matrix_data S R → degree_bound_with_exponent S R c → pointwise_degree_bound S c → (∀ R' ≥ R, spectral_data_statement S R' (F R')) →
  modular_family_condition S.X S.θ S.sp S.bound_predicate R (iterate_99 F c)

section
variable {P κ : Type} [Fintype κ] (X : Set P) (θ : P → κ → ℂ) (is_toric_image_set : Set P → Prop)
def finite_bounded_covering (ω : ℕ) (V : Set P) : Prop := {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X (theta_specialization θ) is_toric_image_set V W}.Finite ∧ {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X (theta_specialization θ) is_toric_image_set V W}.ncard ≤ ω ∧
  ∀ W, matrix_quadratic_form_bounds.F.is_maximal_irreducible_in X (theta_specialization θ) is_toric_image_set V W → parametric_algebraic_dependence θ (matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) W) ω W
def degree_bound_function_property (f : ℕ → ℕ) : Prop := ∀ d V, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) V → parametric_algebraic_dependence θ (matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) V) d V → ∃ Θ : MvPolynomial κ ℂ,
  complex_structure_matrix Set.univ (f d) Θ ∧ (∃ p ∈ V, eval (θ p) Θ ≠ 0) ∧ ∀ W, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W → W ⊆ V →
    matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 X (theta_specialization θ) is_toric_image_set W < matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 X (theta_specialization θ) is_toric_image_set V → ∀ p ∈ W, eval (θ p) Θ = 0
def fiber_bound_from_delta (c : ℕ → ℕ) : Prop := ∀ δ V, definable_set_via_polynomials X θ Set.univ δ V → finite_bounded_covering X θ is_toric_image_set (c δ) V
structure product_dimension_structure (exists_bounded_solution_with_divisibility : Set P → Prop) (j s : ℕ) (nullstellensatz_hyp : Set (Fin j → P) → Prop) (derivation_expansion : (Fin j → P) → Set (Fin j → P)) : Prop where
  sub : ∀ Z, nullstellensatz_hyp Z → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (Set.univ.pi fun _ => X) (theta_specialization fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) Z
  finsupp_of_tuple : {Z | nullstellensatz_hyp Z}.Countable ∧ ∀ p ∈ Set.univ.pi fun _ => X, IsLeast {Z | nullstellensatz_hyp Z ∧ p ∈ Z} (derivation_expansion p)
  up : ∀ Y (Z : Fin j → Set P) (p : Fin j → P), exists_bounded_solution_with_divisibility Y → (∀ i, is_toric_image_set (Z i) ∧ p i ∈ Y ∩ Z i) → ∀ T, IsLeast {T | is_toric_image_set T ∧ Y ⊆ T} T →
    (∀ i, Z i ⊆ T) → ∃ p' : Fin j → P, (∀ i, p' i ∈ X ∧ valid_params_probabilistic_independence_bounds (θ (p i)) (θ (p' i))) ∧ (matrix_quadratic_form_bounds.F.dim (Set.univ.pi fun _ => X)
      (theta_specialization fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) (derivation_expansion p') : ℤ) ≤ s + ∑ i, ((matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) (Z i) : ℤ) +
        matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) Y - matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) T)
  low : ∀ V Y (p : Fin j → P), matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) V → IsLeast {Y | exists_bounded_solution_with_divisibility Y ∧ V ⊆ Y} Y → (∀ i, p i ∈ V) →
    (Set.univ.pi fun _ => V) ⊆ derivation_expansion p → j * matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) Y ≤ matrix_quadratic_form_bounds.F.dim (Set.univ.pi fun _ => X)
      (theta_specialization fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) (derivation_expansion p)
end
def iterate_covering_property : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 is_toric_image_set b f, matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X θ 𝒯 → matrix_quadratic_form_bounds.F.least_witness_exists X (theta_specialization θ) is_toric_image_set → growth_param_conditions b →
  Fintype.card κ ≤ b → parametric_algebraic_dependence θ (matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) X) b X → Monotone f → (∀ x, A 1 x ≤ f x) → degree_bound_function_property X θ is_toric_image_set f →
    fiber_bound_from_delta X θ is_toric_image_set fun δ => f^[3 * b + 9] (δ + b)
def degree_growth_transfer : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 is_toric_image_set exists_bounded_solution_with_divisibility b (c : ℕ → ℕ), matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X θ 𝒯 → matrix_quadratic_form_bounds.F.least_witness_exists X (theta_specialization θ) is_toric_image_set →
  matrix_quadratic_form_bounds.F.least_witness_exists X (theta_specialization θ) exists_bounded_solution_with_divisibility → (∀ Z, is_toric_image_set Z → exists_bounded_solution_with_divisibility Z) → growth_param_conditions b → Fintype.card κ ≤ b → Monotone c → (∀ R j, j ≤ R → ∃ nullstellensatz_hyp derivation_expansion, product_dimension_structure X θ is_toric_image_set exists_bounded_solution_with_divisibility j b nullstellensatz_hyp derivation_expansion ∧
    ∀ 𝒢 : Set (MvPolynomial (Fin 0 ⊕ (Fin j → κ)) ℤ), valuation_matrix_data R 𝒢 → finite_bounded_covering (Set.univ.pi fun _ => X) (fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) nullstellensatz_hyp (c R)
      (approximation_structure_probabilistic_independence_bounds (Set.univ.pi fun _ => X) (fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) 𝒢 0)) → degree_bound_function_property X θ is_toric_image_set fun d => A 3 (c (A 3 (d + b)) + d + b)

variable (F : ℕ → ℕ) (S : zeta_measure_structure)
def basis_good_condition {g : ℕ} (B : augmented_filter_structure g) (R : ℕ) : Prop := bounded_integral_element_bounded_integrality B.D R ∧ bounded_integral_element_bounded_integrality B.transfer_structure_transfer_structure_and_integral_closure R ∧ bounded_integral_element_bounded_integrality B.E R ∧ ∀ i, neighborhood_structure R (B.ρ (Pi.single i 1))
def size_bound_condition_good_triples_height {g M : ℕ} (a : separating_model_data g M) (R : ℕ) : Prop := good_triples_height.parameter_size_constraints_complexity_degree_bounds a.𝒟 R ∧ basis_good_condition a.B R
def is_pull_family (k : ℕ) (Q : ∀ g M (a : separating_model_data g M), pair_nb_condition S a → ℕ → Prop) : Prop := ∀ g M, good_triples_height.OpSubgroupStructure k g M → ∀ a f R, size_bound_condition_good_triples_height a R → Q g M a f R
def transfer_property_matrix_determinant_diophantine_approximation : Prop := ∀ g M, good_triples_height.OpSubgroupStructure 9 g M → ∀ a : separating_model_data g M, ∃ f : pair_nb_condition S a, ∀ R, size_bound_condition_good_triples_height a R → differential_matrix_data f.closure_transfer_across_spans (F R)
def basis_extension_statement : Prop := ∀ g (D : data_bundle_almost_complex_lattice_automorphic) R, g ≤ R → bounded_integral_element_bounded_integrality D R → ∃ B : augmented_filter_structure g, B.D = D ∧ basis_good_condition B (F R)
def analytic_continuation_at_level_six : Prop := is_pull_family S 6 fun g M a _ R => ∀ (e : ℕ) (β : Type) (N : ℕ) (T : Finset (a.B.P a.r)) (l : a.B.P a.r → a.B.L a.r)
  (f : β → MvPolynomial (theta_series_lie_algebra.coefficient_sum_type g a.r M × Fin ((S.C a.B.D).r M)) ℂ), 0 < e → e ≤ R → 1 ≤ N → (∀ k, complex_structure_matrix Set.univ R (f k)) →
  (∀ p ∈ T, good_triples_height.is_bounded_matrix p.1 ∧ divisibility_structure a.B.D R p.2 ∧ good_sequence_properties (l p) p ∧ spectral_gap_data (l p) N ∧ ∀ k, eval (slice_by_index (theta_series_lie_algebra.co M) ((S.C a.B.D).θ M) p) (f k) = 0) →
  F R * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ β' : ℂ → a.B.P a.r, is_good_embedding_p_adic_galois_framework β' ∧ β' 0 = p ∧ p ∈ shifted_set (l p') p' ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, ∀ k, eval (slice_by_index (theta_series_lie_algebra.co M) ((S.C a.B.D).θ M) (β' t)) (f k) = 0) ∧
    ∀ k, compatible_tau_lie k p → (∀ t ∈ Metric.ball (0 : ℂ) 1, β' t ∈ shifted_set k p) → matrix_quadratic_form_bounds.is_algebraically_dependent (1 + product_height (k ⊓ l p') p) fun t => to_lex_ordering (β' t)
def dimensional_cardinality_bound : Prop := is_pull_family S 7 fun _ _ a f R => spectral_data_statement f.closure_transfer_across_spans R (F R) ∧ ∀ e V, 0 < e → e ≤ R → definable_set_via_polynomials f.closure_transfer_across_spans.X f.closure_transfer_across_spans.θ Set.univ R V → ∀ s ∈ a.B.X a.r,
  ∀ (k : ℕ) (N : ℝ) (T : Finset (a.B.P a.r)), 1 ≤ N →
    (∀ p ∈ T, p ∈ V ∧ f.closure_transfer_across_spans.sd p = k ∧ theta_series_lie_algebra.height_bounds_and_theta_series_approximation.lie_algebra_approximation_property a.𝔲 N s.1 p.1 ∧ sc_reaches_class a.B.E N (a.B.shifted_value p) (a.B.shifted_value s)) →
    (∀ p ∈ T, ∀ q ∈ T, valid_params_probabilistic_independence_bounds (a.θ S p) (a.θ S q) → p = q) → F R * N ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, level_relation f.closure_transfer_across_spans.X f.closure_transfer_across_spans.θ f.closure_transfer_across_spans.sp V p
def main_statement_finite_dimensional : Prop := is_pull_family S 7 fun _ _ _ f R => cocycle_vanishing f.closure_transfer_across_spans (F R)
def condition_8_existence_of_approximant : Prop := is_pull_family S 8 fun g M a _ R => ∀ (l : a.B.L a.r) x, good_sequence_properties l x → spectral_gap_data l R →
  complex_invariance (F R) fun z : theta_series_lie_algebra.coefficient_sum_type g a.r M × Fin ((S.C a.B.D).r M) → ℂ => ∃ p ∈ jet_universe_contains_special_set M (shifted_set l x), valid_params_probabilistic_independence_bounds (slice_by_index (theta_series_lie_algebra.co M) ((S.C a.B.D).θ M) p) z
def good_matrix_product_closure : Prop := is_pull_family S 8 fun _ _ a f R => complex_invariance (F R) fun z : (f.closure_transfer_across_spans.κ → ℂ) × (Fin ((S.C a.B.E).r 3) → ℂ) => ∃ p ∈ a.B.X a.r, valid_params_probabilistic_independence_bounds (a.θ S p) z.1 ∧
  valid_params_probabilistic_independence_bounds ((S.C a.B.E).θ 3 (a.B.shifted_value p)) z.2
def main_bessel_function_bound : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : vector_field_and_frame_conditions) [NumberField k] ξ, conjugate_root_condition (S.C D) y k ξ → (S.C D).monotone_predicate_le k y' →
  H.choice_admissibility D y (A ^ F R) ∨ p_adic_condition k (fun O => H.diophantine_triple_conditions (S.C D) y O ∨
    (inner_derivation_mod (scaling_factor_existence ((S.C D).θ 3 y)) (scaling_factor_existence ((S.C D).θ 3 y')) O ∧ y' ∉ almost_complex_lattice_automorphic.jet_universe_contains_special_set (D.tag_of 3) {y})) (ht ξ / A + A ^ F R)
def height_growth_for_collection : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → ∀ y (k : vector_field_and_frame_conditions) [NumberField k] ξ (t : ℝ), conjugate_root_condition (S.C D) y k ξ →
  p_adic_condition k (H.diophantine_triple_conditions (S.C D) y) t → ht ξ ≤ F R * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + (Module.finrank ℚ k : ℝ) ^ 2)
def two_point_dichotomy_statement : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : vector_field_and_frame_conditions) [NumberField k₀] [NumberField k],
  (S.C D).monotone_predicate_le k₀ y → k₀ ≤ k → (S.C D).monotone_predicate_le k y' → sc_reaches_class D (A ^ F R) y y' ∨
    p_adic_condition k (inner_derivation_mod (scaling_factor_existence ((S.C D).θ 3 y)) (scaling_factor_existence ((S.C D).θ 3 y'))) (normalized_log_discriminant_height_bounds_and_theta_series_approximation k₀ / A + (A + Module.finrank ℚ k) ^ F R)
def main_conjecture_chain_4 : Prop := ∀ F S, fast_growing_extends_ackermann F → fast_growing_bounds_algebraic.uniform_filtration_lift_structure F S → main_bessel_function_bound F S → height_growth_for_collection F S → fast_growing_bounds_algebraic.number_theoretic_transfer (iterate_99 F) S
def main_statement_part2 : Prop := is_pull_family S 8 fun _ _ _ f R => degree_bound_or_galois f.closure_transfer_across_spans R (F R)
def final_estimate : Prop := is_pull_family S 8 fun _ _ _ f R => pointwise_degree_bound f.closure_transfer_across_spans (F R)
def condition_9_property_diophantine_approximation_bounds_8_2 : Prop := is_pull_family S 9 fun _ _ _ f R => inductive_fibration_condition f.closure_transfer_across_spans F (F R)
def instantiated_finiteness_property : Prop := is_pull_family S 9 fun _ _ _ f R => finite_witness_with_height_bound f.closure_transfer_across_spans.X f.closure_transfer_across_spans.θ f.closure_transfer_across_spans.is_toric_image_set f.closure_transfer_across_spans.bound_predicate R (F R)
def level9_witness_bound : Prop := is_pull_family S 9 fun _ _ a f R => a.𝔲 = ⊥ → fiber_bound_from_delta f.closure_transfer_across_spans.X f.closure_transfer_across_spans.θ f.closure_transfer_across_spans.is_toric_image_set fun δ => F (δ + R)
def monotone_bound_existence_diophantine_approximation_bounds_8_3 : Prop := inductive_hypothesis_for_structure S fun _ r M 𝔲 B _ _ θ => 𝔲 = ⊥ → ∃ c, Monotone c ∧ fiber_bound_from_delta (B.X r) θ (is_toric_image_set M 𝔲) c

section
variable {n g r : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)
def good_parameters_condition (R : ℕ) : Prop := choice_admissibility D R ∧ g + r ≤ R ∧ basis_good_condition B R ∧ neighborhood_structure R e.α ∧ (∀ i, neighborhood_structure R (e.ρ (Pi.single i 1))) ∧ theta_series_lie_algebra.bounded_rational_submodule 𝔲 R
def pair_correlation_complexity {κ : Type} (θ : B.P r → κ → ℂ) (M : ℕ) (Γ : Subgroup (gl_int n)) (c : ℕ → ℕ) : Prop := ∀ δ,
  (∀ V, involutive_structure D.bot_2 μ₀ Γ δ V → definable_set_via_polynomials (B.X r) θ Set.univ (c δ) (jet_universe_contains_special_set M (e.σ '' V))) ∧
  ∀ Z, definable_set_via_polynomials (B.X r) θ Set.univ δ Z → involutive_structure D.bot_2 μ₀ Γ (c δ) {μ ∈ affine_set D μ₀ | e.σ μ ∈ Z}
end
def decomposition_existence_statement : Prop := uniform_property_wrapper fun _ D μ₀ => ∀ R, growth_param_conditions R → choice_admissibility D R → ∃ (g r : ℕ) (B : augmented_filter_structure g) (𝔲 : theta_series_lie_algebra.Sub r) (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲), good_parameters_condition e (F R)
def factorial_divisibility_condition : Prop := universal_tuple_predicate fun _ D μ₀ _ _ _ _ e => ∀ R, good_parameters_condition e R → ∀ M, 0 < M → (F R).factorial ∣ M → ∃ Γ, e.arithmetic_group_condition_automorphic_transfer_framework M Γ ∧ witt_eval2_map_commute D μ₀ Γ (F (R + M))
def bounded_growth_condition_diophantine_approximation_bounds_8 : Prop := universal_tuple_predicate fun _ _ _ g _ B _ e => ∀ R M Γ, good_parameters_condition e R → good_triples_height.OpSubgroupStructure 9 g M → M ≤ R → e.arithmetic_group_condition_automorphic_transfer_framework M Γ →
  pair_correlation_complexity e (slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M)) M Γ fun δ => F (δ + R)
def monotone_bound_condition : Prop := universal_tuple_predicate fun _ _ _ _ _ B _ e => matrix_quadratic_form_bounds.chain_threshold_structure fun M => 3 ∣ M → ∀ Γ, e.arithmetic_group_condition_automorphic_transfer_framework M Γ → ∃ c, Monotone c ∧
  pair_correlation_complexity e (slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M)) M Γ c
def localization_property : Prop := uniform_property_wrapper fun _ D μ₀ => ∀ Γ C, automorphic_transfer_framework.galois_scheme_definitions D μ₀ Γ → bounded_finiteness_of_irreducible_components D.bot_2 μ₀ Γ C → bounded_finiteness_of_irreducible_components D μ₀ Γ C
def refined_iterate_covering : Prop := uniform_property_wrapper fun _ D μ₀ => ∀ Λ Γ R (C : ℕ → ℕ), growth_param_conditions R → choice_admissibility D R → witt_eval2_map_commute D μ₀ Λ R → witt_eval2_map_commute D μ₀ Γ R → Monotone C →
  bounded_finiteness_of_irreducible_components D μ₀ Λ C → bounded_finiteness_of_irreducible_components D μ₀ Γ fun δ => A 1 (C (A 1 (δ + R)) + R)
def goal_g : Prop := localization_property → refined_iterate_covering → ∀ F S, fast_growing_extends_ackermann F → (∀ R, growth_param_conditions R → F R ≤ ack 21 R) → transfer_property_matrix_determinant_diophantine_approximation F S → decomposition_existence_statement F → factorial_divisibility_condition F → bounded_growth_condition_diophantine_approximation_bounds_8 F S → level9_witness_bound F S → uniform_bounded_finiteness
def linear_independence_existence_diophantine_approximation_bounds_8 : Prop := uniform_property_wrapper fun _ D μ₀ => ∀ R, growth_param_conditions R → choice_admissibility D R →
  (∀ x ∈ to_onnf_abbrev D.L D.w ℚ 0, (∀ v ∈ to_onnf_abbrev D.L D.w ℚ 1 ∪ to_onnf_abbrev D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0) →
    ∃ (g r : ℕ) (B : augmented_filter_structure g) (𝔲 : theta_series_lie_algebra.Sub r) (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲), B.D.n = 0 ∧ good_parameters_condition e (F R)
def zero_dimension_growth_condition : Prop := universal_tuple_predicate fun _ _ _ g _ B _ e => B.D.n = 0 → ∀ R M Γ, good_parameters_condition e R → good_triples_height.OpSubgroupStructure 9 g M → M ≤ R → e.arithmetic_group_condition_automorphic_transfer_framework M Γ →
  pair_correlation_complexity e (fun x => theta_series_lie_algebra.co M x.1) M Γ fun δ => F (δ + R)
def main_implication_ackermann10 : Prop := localization_property → refined_iterate_covering → ∀ F, fast_growing_structure F → (∀ R, growth_param_conditions R → F R ≤ ack 10 R) → linear_independence_existence_diophantine_approximation_bounds_8 F → factorial_divisibility_condition F → zero_dimension_growth_condition F → ackermann_bound_with_non_degeneracy_diophantine_approximation_bounds_8
def axiom_main_conclusion : Prop := localization_property → refined_iterate_covering → ∀ S, monotone_bound_condition S → monotone_bound_existence_diophantine_approximation_bounds_8_3 S → existence_of_some_bound
end diophantine_approximation_bounds_7
