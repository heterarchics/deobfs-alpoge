import Proofs.bounded_algebraic_definability
import Proofs.orbit_growth_bounds

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.Q
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure MvPolynomial
open fast_growing_bounds_algebraic (growth_param_conditions A fast_growing_structure fast_growing_extends_ackermann complex_invariance)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization)
def local_chart_structure_nonvanishing_interpolation {P κ : Type} [Fintype κ] (Θ : P → κ → ℂ) (R : ℕ) (W : Set P) : Prop := complex_invariance R fun z => ∃ p ∈ W, valid_params_probabilistic_independence_bounds (Θ p) z
def hilbert_irreducibility_condition : Prop := ∀ (κ : Type) [Fintype κ] R, growth_param_conditions R → Fintype.card κ ≤ R →
  (∀ η (𝓔 : Set (MvPolynomial (Option κ) ℤ)), polynomial_data_structure R η → (∀ P ∈ 𝓔, spectral_gap_data R P) →
    complex_invariance (A 9 R) fun x : κ → ℂ => ∀ P ∈ 𝓔, ∀ s : ℂ, s ≠ 0 → aeval (fun o => o.elim η (s • x)) P = 0) ∧
  ∀ C : (κ → ℂ) → Prop, complex_invariance R C → ∃ η, polynomial_data_structure (A 20 R) η ∧ ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔, spectral_gap_data (A 20 R) P) ∧
    ∀ x, (∀ P ∈ 𝓔, aeval (fun o => o.elim η x) P = 0) ↔ ∀ f : MvPolynomial κ ℂ, (∀ y, C y → eval y f = 0) → eval x f = 0
def minimal_prime_finite : Prop := uniform_property_wrapper fun _ D μ₀ => ∀ Λ Γ V, Λ ≤ Γ → automorphic_transfer_framework.galois_scheme_definitions D μ₀ Λ → automorphic_transfer_framework.galois_scheme_definitions D μ₀ Γ →
  theta_series_lie_algebra.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D μ₀ Γ) V → theta_series_lie_algebra.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D.bot_2 μ₀ Λ) V ∧
    ∀ W, good_pair_relation D μ₀ Γ V W → ∃ 𝒲 : Set (Set _), (∀ W₀ ∈ 𝒲, good_pair_relation D.bot_2 μ₀ Λ V W₀) ∧ W = Set.sUnion 𝒲
variable (F : ℕ → ℕ) (S : zeta_measure_structure)
def evaluation_structure_derivation_wronskian_galois_invariance : Prop := ∀ g r M R (B : augmented_filter_structure g), good_triples_height.OpSubgroupStructure 9 g M → good_triples_height.size_bound_condition_good_triples_height g r M R → basis_good_condition B R → let Θ := slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M)
  (∀ (l : B.L r) x, good_sequence_properties l x → augmented_filter_structure.spectral_gap_data l R → local_chart_structure_nonvanishing_interpolation Θ (F R) (jet_universe_contains_special_set M (shifted_set l x))) ∧ ∀ V, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (B.X r) (theta_specialization Θ) V → local_chart_structure_nonvanishing_interpolation Θ R V →
    {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in (B.X r) (theta_specialization Θ) (is_toric_image_set M ⊥) V W}.Finite ∧ {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in (B.X r) (theta_specialization Θ) (is_toric_image_set M ⊥) V W}.ncard ≤ F R ∧
      ∀ W, matrix_quadratic_form_bounds.F.is_maximal_irreducible_in (B.X r) (theta_specialization Θ) (is_toric_image_set M ⊥) V W → local_chart_structure_nonvanishing_interpolation Θ (F R) W
def combined_conjecture_instance : Prop := good_params_for_seven_diophantine_approximation_bounds_8 → large_k_property_instances (fun F S => transfer_property_matrix_determinant_diophantine_approximation F S ∧ condition_8_existence_of_approximant F S ∧ instantiated_finiteness_property F S) evaluation_structure_derivation_wronskian_galois_invariance
def cross_domain_galois_bound : Prop := universal_tuple_predicate fun n D μ₀ g r B _ e => ∀ R M Λ, good_parameters_condition e R → good_triples_height.OpSubgroupStructure 9 g M → M ≤ R → e.arithmetic_group_condition_automorphic_transfer_framework M Λ → ∀ μ₁ ∈ affine_set D μ₀, ∃ k ≤ F R,
  ∃ (χ : theta_series_lie_algebra.coefficient_sum_type g r M × Fin ((S.C B.D).r M) → vec_2 n ℚ) (f : _ → automorphic_transfer_framework.period_domain_seminorm_axiom_bundle D μ₀ → ℂ), (∀ i, rational_bounded_by (F R) (χ i) ∧ modular_form_structure D μ₀ Λ k (χ i) (f i)) ∧
    ∀ μ Y, matrix_factorization_of_submodule D μ₀ μ Y → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i Y = s * slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M) (e.σ μ) i
def subring_containment_property : Prop := universal_tuple_predicate fun _ _ _ g _ _ _ e => ∀ R N M Λ, good_parameters_condition e R → good_triples_height.OpSubgroupStructure 9 g M → N * (F R).factorial ∣ M → e.arithmetic_group_condition_automorphic_transfer_framework M Λ →
  ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
def lie_ideal_nilpotent_extension : Prop := universal_tuple_predicate fun _ D μ₀ _ _ _ _ e => ∀ R (U : nat_le_mul_class _), good_parameters_condition e R → (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) →
  U ≤ Submodule.span ℚ {x ∈ U | rational_bounded_by R x} → (h_omega_set D μ₀ U).Nonempty → augmented_filter_structure.spectral_gap_data (e.lie_subalgebra_from_embedding U) (F R)
def main_conjunction_implies_result : Prop := hilbert_irreducibility_condition → minimal_prime_finite → good_params_for_seven_diophantine_approximation_bounds_8 → period_map_analyticity → ∀ F S, fast_growing_structure F → (∀ R, growth_param_conditions R → F R ≤ ack 23 R) → fast_growing_bounds_algebraic.uniform_filtration_lift_structure F S →
  decomposition_existence_statement F → factorial_divisibility_condition F → bounded_growth_condition_diophantine_approximation_bounds_8 F S → evaluation_structure_derivation_wronskian_galois_invariance F S → cross_domain_galois_bound F S → subring_containment_property F → lie_ideal_nilpotent_extension F → measure_minkowski_constructions
end diophantine_approximation_bounds_7.Q
