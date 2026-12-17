import Proofs.congruence_subgroup_bound_2
import Proofs.good_triples_height
import Proofs.matrix_cover_decomp
import Proofs.axiom_bundle_chains

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_ideal_dimension_bounds
open matrix_quadratic_form_bounds Matrix MvPolynomial good_triples_height
open approximation_growth_bounds (growth_param_conditions E definable_set_via_polynomials complex_structure_matrix)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def reindex_family_via_equiv_structure_transfer_via_reindexing : (j : ℕ) → (Fin j → triplet_structure (g + r)) → triplet_structure (g * j + r * j)
  | 0, _ => 0
  | j + 1, p => combine_integrals (reindex_family_via_equiv_structure_transfer_via_reindexing j (Fin.init p)) (p (Fin.last j))
def sd (T : triplet_structure (g + r)) : ℕ := product_height (minimal_sub_object T) T
def diophantine_approximation_structure_automorphic_transfer_framework (M : ℕ) (S : Set (triplet_structure (g + r))) : Prop := ∃ 𝔥 T, good_sequence_properties 𝔥 T ∧ pair_well_formed g ⊥ ≤ 𝔥 ∧ S = jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T)
abbrev vector_weight_support (M : ℕ) (W : Set (triplet_structure (g + r))) : Prop := F.is_irreducible_component_irreducible_component_dimension_3 (extended_siegel_domain g r) (F.theta_specialization (co M)) W
abbrev good_dim (M : ℕ) (W : Set (triplet_structure (g + r))) : ℕ := F.dim (extended_siegel_domain g r) (F.theta_specialization (co M)) W
abbrev relation_monotone_zero_level (M : ℕ) (W : Set (triplet_structure (g + r))) : ℤ := F.codimension_irreducible_component_dimension_3 (extended_siegel_domain g r) (F.theta_specialization (co M)) (diophantine_approximation_structure_automorphic_transfer_framework M) W
abbrev good_pair_relation (M : ℕ) (V W : Set (triplet_structure (g + r))) : Prop := F.is_maximal_irreducible_in (extended_siegel_domain g r) (F.theta_specialization (co M)) (diophantine_approximation_structure_automorphic_transfer_framework M) V W
abbrev cluster_set_def (M : ℕ) (K : Subfield ℂ) (p : triplet_structure (g + r)) : Set (triplet_structure (g + r)) := F.unit_avoidance_subset (extended_siegel_domain g r) (co M) K p
structure lifting_condition_integrality_embedding_bounded (g M : ℕ) : Prop where
  good : good_function_structure_probabilistic_independence_bounds g M (1 / N.truncated_composition_in_kernel g) (all_valid_partitions_finset g M)
  main_existence_with_rank : ∀ r (𝔥 : Lie (g + r)) T, good_sequence_properties 𝔥 T → vector_weight_support M (jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T)) ∧ good_dim M (jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T)) = product_height 𝔥 T ∧
    F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 (co M) F.algebraic_closure_Q_in_C) (jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T))
  gen : ∀ r (K : Subfield ℂ), IsAlgClosed K → ∀ p ∈ extended_siegel_domain g r, vector_weight_support M (cluster_set_def M K p) ∧ good_dim M (cluster_set_def M K p) = rank_in_subset K (co M p) ∧
    ∀ W, p ∈ W → W ⊆ cluster_set_def M K p → relation_monotone_zero_level M W = sd p - good_dim M W
def W_x_T_l (g M : ℕ) : Prop := ∀ r (𝔨 : Lie (g + r)) T, compatible_tau_lie 𝔨 T → F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.theta_specialization (co M)) (jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔨 T))
def approximation_condition_torus_fourier_theta_series : Prop := main_prop_statement_good_triples_height → spectral_and_dimension_conditions 6 → condition_multivariate_polynomial_vanishing 7 → ∀ g M, OpSubgroupStructure 7 g M → lifting_condition_integrality_embedding_bounded g M ∧ W_x_T_l g M
def prop_forall_lambda_zero : Prop := ∀ g r j M, (∃ π : Fin j → coefficient_sum_type (g * j) (r * j) M → coefficient_sum_type g r M, ∀ p : Fin j → triplet_structure (g + r), (∀ i, p i ∈ extended_siegel_domain g r) →
    reindex_family_via_equiv_structure_transfer_via_reindexing j p ∈ extended_siegel_domain (g * j) (r * j) ∧ ∀ k, co M (reindex_family_via_equiv_structure_transfer_via_reindexing j p) k = ∏ i, co M (p i) (π i k)) ∧
  ∀ M', 0 < M' → M ∣ M' → ∃ ι : coefficient_sum_type g r M → coefficient_sum_type g r M', ∀ T k, co M T k = co M' T (ι k)
def degree_additivity_via_cartan_subalgebra : Prop := ∀ g₁ r₁ g r, ∀ s ∈ extended_siegel_domain g₁ r₁, ∀ T ∈ extended_siegel_domain g r, ∃ 𝔨, compatible_tau_lie 𝔨 T ∧
  shifted_set 𝔨 T = {T' | good_sequence_properties (minimal_sub_object (combine_integrals s T)) (combine_integrals s T')} ∧ sd (combine_integrals s T) = sd s + product_height 𝔨 T
def ultrafilter_limit_structure_probabilistic_independence_bounds_3 : Prop := ∀ g r j (𝔩 : Lie (g + r)) τ₀ (p : Fin j → triplet_structure (g + r)), compatible_tau_lie 𝔩 τ₀ → (∀ i, p i ∈ shifted_set 𝔩 τ₀) →
  sd (reindex_family_via_equiv_structure_transfer_via_reindexing j p) ≤ (g + r) ^ 2 + ∑ i, product_height (𝔩 ⊓ minimal_sub_object (p i)) (p i)
def valuation_subadditivity_lie_ideal_dimension_bounds : Prop := (∀ g r M M', lifting_condition_integrality_embedding_bounded g M → lifting_condition_integrality_embedding_bounded g M' → M ∣ M' → ∀ T ∈ extended_siegel_domain g r, algebraic_dependence_over_subfield_theta_series_lie_algebra F.algebraic_closure_Q_in_C (co M T) (co M' T)) ∧
  ∀ g₁ r₁ g r M (K : Subfield ℂ), lifting_condition_integrality_embedding_bounded g₁ M → lifting_condition_integrality_embedding_bounded g M → ∀ s ∈ extended_siegel_domain g₁ r₁, ∀ T ∈ extended_siegel_domain g r,
    rank_in_subset K (co M s) + rank_in_subset (pair_action_identity K (co M s)) (co M T) ≤ rank_in_subset K (co M (combine_integrals s T))
def lub_bound_property : Prop := ∀ g r j M M' (V : Set (triplet_structure (g + r))) (K : Subfield ℂ) (c₀ : coefficient_sum_type g r M) (I : Fin (good_dim M V) → coefficient_sum_type g r M) k
  (p : Fin j → triplet_structure (g + r)), lifting_condition_integrality_embedding_bounded g M → W_x_T_l g M → lifting_condition_integrality_embedding_bounded g M' → (∀ i ≤ j, lifting_condition_integrality_embedding_bounded (g * i) M') → M ∣ M' → vector_weight_support M V → Countable K →
  IsAlgClosed K → F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 (co M) K) V →
  (∀ 𝔩 τ, compatible_tau_lie 𝔩 τ → V ⊆ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔩 τ) → k ≤ product_height 𝔩 τ) → (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) →
  AlgebraicIndependent K (fun x : Fin j × Fin (good_dim M V) => F.proportional_entries_from (co M) c₀ (p x.1) (I x.2)) → j * k ≤ sd (reindex_family_via_equiv_structure_transfer_via_reindexing j p)

def bounded_strip_region {σ : Type} (Z : ℕ) (f : MvPolynomial σ ℤ) : Prop := f.totalDegree ≤ Z ∧ ∀ m, |f.coeff m| ≤ 2 ^ Z
def construct_step_element (g r M w Z : ℕ) : Set (triplet_structure (g + r)) := {T ∈ extended_siegel_domain g r | ∀ c : Fin (w + 2) → coefficient_sum_type g r M,
  ∃ f : MvPolynomial (Fin (w + 2)) ℤ, f ≠ 0 ∧ bounded_strip_region Z f ∧ (∃ k, f.IsHomogeneous k) ∧ aeval (co M T ∘ c) f = 0}
def finite_bounded_covering (M ω : ℕ) (V : Set (triplet_structure (g + r))) : Prop :=
  {W | good_pair_relation M V W}.Finite ∧ {W | good_pair_relation M V W}.ncard ≤ ω ∧ ∀ W, good_pair_relation M V W → parametric_algebraic_dependence (co M) (good_dim M W) ω W
def gamma_condition : Prop := instantiated_finiteness_property → ∀ g M, OpSubgroupStructure 9 g M → lifting_condition_integrality_embedding_bounded g M → ∀ r w R, size_bound_condition_good_triples_height g r M R → w ≤ R →
  F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 (co M) F.algebraic_closure_Q_in_C) (construct_step_element g r M w R) ∧ finite_bounded_covering M (E (700 * ((g + r) ^ 2 + 3)) R) (construct_step_element g r M w R)
def polynomial_surjectivity_property (g r M R : ℕ) : Prop := ∀ c₀ : coefficient_sum_type g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (coefficient_sum_type g r M)) ℤ),
  (∀ f ∈ 𝓔, linear_recurrence_and_polynomial_bounds.integer_matrix_properties f R (2 ^ R) ∧ ∀ T ∈ extended_siegel_domain g r, co M T c₀ ≠ 0 →
    aeval (fun o : Option (coefficient_sum_type g r M) => o.elim (height_bounds_and_theta_series_approximation.epsilon_M M) (F.proportional_entries_from (co M) c₀ T)) f = 0) ∧
  ∀ x : coefficient_sum_type g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (coefficient_sum_type g r M) => o.elim (height_bounds_and_theta_series_approximation.epsilon_M M) x) f = 0) → bounded_prime_predicate (all_valid_partitions_finset g M) x →
    ∃ T ∈ extended_siegel_domain g r, co M T c₀ ≠ 0 ∧ F.proportional_entries_from (co M) c₀ T = x
def nonvanishing_polynomial_condition_subvariety_transcendence_framework (M D : ℕ) (V : Set (triplet_structure (g + r))) : Prop := ∃ Θ : MvPolynomial (coefficient_sum_type g r M) ℂ, complex_structure_matrix Set.univ D Θ ∧
  (∃ T ∈ V, eval (co M T) Θ ≠ 0) ∧ ∀ W, vector_weight_support M W → W ⊆ V → relation_monotone_zero_level M W < relation_monotone_zero_level M V → ∀ T ∈ W, eval (co M T) Θ = 0
def filter_mul_step (n e : ℕ) : ℕ := n * (e + 1) ^ (n + 1)
def degree_growth_transfer : Prop := ∀ g r j M M' e R ω (V : Set (triplet_structure (g + r))), lifting_condition_integrality_embedding_bounded g M → W_x_T_l g M → lifting_condition_integrality_embedding_bounded g M' → (∀ i ≤ j, lifting_condition_integrality_embedding_bounded (g * i) M') → M ∣ M' →
  growth_param_conditions R → filter_mul_step (Fintype.card (coefficient_sum_type g r M)) e + (g + r) ^ 2 < j → j ≤ R → e ≤ R → M' ≤ R → Fintype.card (coefficient_sum_type g r M) ≤ R →
  Fintype.card (coefficient_sum_type g r M') ≤ R → Fintype.card (coefficient_sum_type (g * j) (r * j) M') ≤ R → polynomial_surjectivity_property g r M' R → R ≤ ω → vector_weight_support M V →
  parametric_algebraic_dependence (co M) (good_dim M V) e V → (∀ w ≤ E 1 R, F.ring_like_structure_on_relation (extended_siegel_domain (g * j) (r * j)) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 (co M') F.algebraic_closure_Q_in_C)
    (construct_step_element (g * j) (r * j) M' w (E 3 R)) ∧ finite_bounded_covering M' ω (construct_step_element (g * j) (r * j) M' w (E 3 R))) → nonvanishing_polynomial_condition_subvariety_transcendence_framework M (E 6 ω) V
def iterate_covering_property : Prop := ∀ g r M b (f : ℕ → ℕ), lifting_condition_integrality_embedding_bounded g M → growth_param_conditions b → Fintype.card (coefficient_sum_type g r M) ≤ b →
  parametric_algebraic_dependence (co M) (good_dim M (extended_siegel_domain g r)) b (extended_siegel_domain g r) → Monotone f → (∀ x, x ≤ f x) →
  (∀ e (V : Set (triplet_structure (g + r))), vector_weight_support M V → parametric_algebraic_dependence (co M) (good_dim M V) e V → nonvanishing_polynomial_condition_subvariety_transcendence_framework M (f e) V) →
  ∀ δ V, definable_set_via_polynomials (extended_siegel_domain g r) (co M) Set.univ δ V → finite_bounded_covering M ((fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b)) V
def level9_witness_bound : Prop := ∀ g M, OpSubgroupStructure 9 g M → ∀ r δ V, definable_set_via_polynomials (extended_siegel_domain g r) (co M) Set.univ δ V →
  ∃ ω, ω * ω ≤ ack 8 (δ + M + r) ∧ finite_bounded_covering M ω V
def main_implication_prop_lie_ideal_dimension_bounds : Prop := (∀ g M, OpSubgroupStructure 7 g M → lifting_condition_integrality_embedding_bounded g M ∧ W_x_T_l g M) → finite_ideal_generator_completeness_good_triples_height → bounded_counting_condition → instantiated_finiteness_property → gamma_condition → degree_growth_transfer → iterate_covering_property → level9_witness_bound
def secondary_implication_prop : Prop := main_conjecture_unfolded → main_prop_statement_good_triples_height → spectral_and_dimension_conditions 6 → existence_of_symmetric_decomposition_theta_series_lie_algebra 6 → level9_witness_bound → congruence_subgroup_finiteness_bound ∧ congruence_subgroup_finiteness_bound_variant
end theta_series_lie_algebra.lie_ideal_dimension_bounds
