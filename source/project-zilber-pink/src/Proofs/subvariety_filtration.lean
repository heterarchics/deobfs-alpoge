import Proofs.bounded_finiteness_property
import Proofs.iterated_power_tower
import Proofs.lie_slice_approximation

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.U
open matrix_quadratic_form_bounds Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

def fiber_set_bounded_dependence_structure (i : Fin j) (a : Fin g) : Fin (j * g) := finProdFinEquiv (i, a)
def reindex_family_via_equiv_structure_transfer_via_reindexing (τ : Fin j → triplet_structure g) : triplet_structure (j * g) := of fun a b =>
  if a.divNat = b.divNat then τ a.divNat a.modNat b.modNat else 0
def has_rational_scaling : Set ℂ := Set.range (Rat.cast : ℚ → ℂ)
abbrev Sub (M : ℕ) (W : Set (triplet_structure g)) : Prop := is_irreducible_component_irreducible_component_dimension_3 (unrestricted_homogeneous_eval_set M) W
abbrev good_dim (M : ℕ) (W : Set (triplet_structure g)) : ℕ := dim (unrestricted_homogeneous_eval_set M) W
abbrev relation_monotone_zero_level (M : ℕ) (W : Set (triplet_structure g)) : ℤ := codimension_irreducible_component_dimension_3 (unrestricted_homogeneous_eval_set M) (lift_matrix_invariance g M) W
abbrev good_pair_relation (M : ℕ) (V W : Set (triplet_structure g)) : Prop := is_maximal_irreducible_in (unrestricted_homogeneous_eval_set M) (lift_matrix_invariance g M) V W
def OpSubgroupStructure (g M : ℕ) : Prop := filtration_pair g M (all_valid_partitions_finset g M) ∧ galois_conjugation_condition g M
def bounded_subvariety_property (K : Set ℂ) (g M δ ω : ℕ) : Prop := ∀ V : Set (triplet_structure g), bounded_degree_cut K M δ V →
  {W | good_pair_relation M V W}.Finite ∧ {W | good_pair_relation M V W}.ncard ≤ ω ∧ ∀ W, good_pair_relation M V W → sparse_generator_exists Set.univ M (good_dim M W) ω W
def nonvanishing_polynomial_condition_subvariety_transcendence_framework (M D : ℕ) (V : Set (triplet_structure g)) : Prop := ∃ Θ : MvPolynomial (separating_model_data g M) ℂ, complex_structure_matrix Set.univ D Θ ∧
  (∃ τ ∈ V, eval (rational_theta_series M τ) Θ ≠ 0) ∧ ∀ W, Sub M W → W ⊆ V → relation_monotone_zero_level M W < relation_monotone_zero_level M V → ∀ τ ∈ W, eval (rational_theta_series M τ) Θ = 0
def fast_growing_structure (K : Subfield ℂ) (S : Set ℂ) (c r : ℕ) : Prop := ∀ n : ℕ,
  Module.Finite K ↥(Submodule.span K (insert 1 S) ^ n) ∧ Module.finrank K ↥(Submodule.span K (insert 1 S) ^ n) ≤ c * (n + 1) ^ r

def product_structure_property : Prop := ∀ g j, (∀ τ : Fin j → triplet_structure g, (∀ i, τ i ∈ symm_implies g) → reindex_family_via_equiv_structure_transfer_via_reindexing τ ∈ symm_implies (j * g) ∧
    ∀ M c, rational_theta_series M (reindex_family_via_equiv_structure_transfer_via_reindexing τ) c = ∏ i, rational_theta_series M (τ i) (c ∘ Sum.map (fiber_set_bounded_dependence_structure i) (fiber_set_bounded_dependence_structure i))) ∧
  (∃ φ : ∀ (R : Type) [CommRing R], (Fin j → matrix_over g R) →ₐ[R] matrix_over (j * g) R, (∀ (R : Type) [CommRing R],
      Function.Injective (φ R) ∧ ∀ A, anti_commutes_with_J (φ R A) ↔ ∀ i, anti_commutes_with_J (A i)) ∧ (∀ A, toR (φ ℚ A) = φ ℝ fun i => toR (A i)) ∧
    ∀ τ : Fin j → triplet_structure g, (∀ i, τ i ∈ symm_implies g) → cast_to_complex (reindex_family_via_equiv_structure_transfer_via_reindexing τ) = φ ℝ fun i => cast_to_complex (τ i)) ∧
  ∀ γ : Fin j → multiplicative_submultiplicative g, ∃ γ' : multiplicative_submultiplicative (j * g), ∀ τ : Fin j → triplet_structure g, (∀ i, τ i ∈ symm_implies g) →
    multiplicative_action_instance γ'.1 (reindex_family_via_equiv_structure_transfer_via_reindexing τ) = reindex_family_via_equiv_structure_transfer_via_reindexing fun i => multiplicative_action_instance (γ i).1 (τ i)
def ultrafilter_limit_structure_probabilistic_independence_bounds_3 : Prop := ∀ g j (𝔩 : Lie g) τ₀ (p : Fin j → triplet_structure g), compatible_tau_lie 𝔩 τ₀ → (∀ i, p i ∈ shifted_set 𝔩 τ₀) →
  sd (reindex_family_via_equiv_structure_transfer_via_reindexing p) ≤ 4 * g ^ 2 + ∑ i, Module.finrank ℂ ↥(slice 𝔩 (p i) ⊓ slice (minimal_sub_object (p i)) (p i))
def lub_bound_property : Prop := ∀ g j M (V : Set (triplet_structure g)) (p : Fin j → triplet_structure g) (k : ℕ), OpSubgroupStructure g M → Sub M V → (∀ i, p i ∈ V) →
  (∀ 𝔩 τ, compatible_tau_lie 𝔩 τ → V ⊆ jet_universe_contains_special_set (lift_matrix_invariance g M) (shifted_set 𝔩 τ) → k ≤ product_height 𝔩 τ) →
  (∀ τ : Fin j → triplet_structure g, (∀ i, τ i ∈ V) → reindex_family_via_equiv_structure_transfer_via_reindexing τ ∈ neighborhood_set_construction M (reindex_family_via_equiv_structure_transfer_via_reindexing p)) → j * k ≤ sd (reindex_family_via_equiv_structure_transfer_via_reindexing p)
def adjoin_closure_property : Prop := ∀ g j M (W : Fin j → Set (triplet_structure g)) (K : Subfield ℂ), OpSubgroupStructure g M → OpSubgroupStructure (j * g) M → Countable K → IsAlgClosed K →
  (∀ i, Sub M (W i)) → ∃ p : Fin j → triplet_structure g, (∀ i, p i ∈ W i ∧ W i ⊆ F.unit_avoidance_subset (symm_implies g) (rational_theta_series M) K (p i)) ∧
    (∀ τ : Fin j → triplet_structure g, (∀ i, τ i ∈ W i) → reindex_family_via_equiv_structure_transfer_via_reindexing τ ∈ F.unit_avoidance_subset (symm_implies (j * g)) (rational_theta_series M) K (reindex_family_via_equiv_structure_transfer_via_reindexing p)) ∧
    ∑ i, good_dim M (W i) ≤ good_dim M (F.unit_avoidance_subset (symm_implies (j * g)) (rational_theta_series M) K (reindex_family_via_equiv_structure_transfer_via_reindexing p))
def dependence_transfer_lemma : Prop := ∀ g M ω R (W : Set (triplet_structure g)), OpSubgroupStructure g M → growth_param_conditions R → M ^ (2 * g) ≤ R → ω ≤ R → Sub M W →
  sparse_generator_exists Set.univ M (good_dim M W) ω W → bounded_degree_cut Set.univ M (E 1 R) W
def degree_growth_transfer : Prop := ∀ g j M μ δ ω R (V : Set (triplet_structure g)), OpSubgroupStructure g M → OpSubgroupStructure (j * g) M → growth_param_conditions R → M ^ (2 * (j * g)) ≤ R → ω ≤ R →
  μ + 4 * g ^ 2 < j → Sub M V → bounded_subvariety_property has_rational_scaling (j * g) M δ ω →
  sparse_generator_exists has_rational_scaling M (μ + j * good_dim M V) δ (reindex_family_via_equiv_structure_transfer_via_reindexing '' {τ : Fin j → triplet_structure g | ∀ i, τ i ∈ V}) → nonvanishing_polynomial_condition_subvariety_transcendence_framework M (E 2 R) V
def implication_to_submodule_condition : Prop := product_structure_property → ultrafilter_limit_structure_probabilistic_independence_bounds_3 → lub_bound_property → adjoin_closure_property → dependence_transfer_lemma → degree_growth_transfer
def algebraic_group_decomposition : Prop := ∀ (K : Subfield ℂ) (S : Set ℂ) (c r e : ℕ), (∀ T : Finset ℂ, T.card ≤ r → fast_growing_structure K T 1 r) ∧ (fast_growing_structure K S c r →
  (∀ S' ⊆ S, fast_growing_structure K S' c r) ∧
  (∀ T : Finset ℂ, (∀ y ∈ T, ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ e ∧ P.eval y = 0 ∧
      ∀ k, P.coeff k ∈ Submodule.span K (insert 1 S) ^ e) → fast_growing_structure K (S ∪ T) (c * ((e + 1) ^ (r + 1)) ^ T.card) r) ∧
  (∀ T : Finset ℂ, (∀ y ∈ T, y ^ 4 ∈ Submodule.span K (insert 1 S) ^ e * Submodule.span K (T : Set ℂ)) →
    fast_growing_structure K (S ∪ T) (c * 4 ^ T.card * (e + 1) ^ r) r) ∧
  ∀ y : Fin (r + 1) → ℂ, (∀ i, y i ∈ Submodule.span K (insert 1 S) ^ e) → ∃ P : MvPolynomial (Fin (r + 1)) K, P ≠ 0 ∧
    P.totalDegree ≤ (r + 1) * (c * ((r + 1) * e + 1) ^ r) ∧ aeval y P = 0)
def zilber_pink_proof : Prop := ∀ g M M', 0 < M' → 2 ∣ M → M ∣ M' → (∀ c : separating_model_data g M, ∃ c' : separating_model_data g M', ∀ τ, rational_theta_series M τ c = rational_theta_series M' τ c') ∧
  ∀ x : separating_model_data g M', ∃ (k : (fin_g_coproduct g → Fin 2) → ℕ) (a : (fin_g_coproduct g → Fin 2) → separating_model_data g M') (b : (fin_g_coproduct g → Fin 2) → separating_model_data g M), ∀ τ ∈ symm_implies g,
    2 ^ g * rational_theta_series M' τ x ^ 4 = ∑ m, epsilon_M M' ^ k m * (rational_theta_series M' τ (a m) * rational_theta_series M τ (b m) ^ 3)
def subring_containment_property : Prop := ∀ g M M' (V : Set (triplet_structure g)), OpSubgroupStructure g M → OpSubgroupStructure g M' → M ∣ M' → Sub M V → ∃ V', Sub M' V' ∧
  jet_universe_contains_special_set (lift_matrix_invariance g M) V' = V ∧ good_dim M' V' = good_dim M V ∧ relation_monotone_zero_level M' V' = relation_monotone_zero_level M V
def main_result_from_hDC : Prop := zilber_pink_proof → subring_containment_property
def main_conjecture_implies_product_sd_lower_bound : Prop := product_structure_property → lub_bound_property
def main_conjecture_implies_slice_dimension_bound : Prop := product_structure_property → ultrafilter_limit_structure_probabilistic_independence_bounds_3
def adjoin_closure_implication : Prop := product_structure_property → adjoin_closure_property
def filter_mul_step (g M e : ℕ) : ℕ := M ^ (2 * g) * (e + 1) ^ (M ^ (2 * g) + 2)
def auxiliary_system_transfer : Prop := ∀ g j M M' e R (V V' : Set (triplet_structure g)), OpSubgroupStructure g M → OpSubgroupStructure g M' → OpSubgroupStructure (j * g) M' → M ∣ M' → growth_param_conditions R → j ≤ R → M' ≤ R →
  M' ^ (2 * g) ≤ R → filter_mul_step g M e ≤ R → Sub M V → Sub M' V' → jet_universe_contains_special_set (lift_matrix_invariance g M) V' = V → sparse_generator_exists Set.univ M (good_dim M V) e V →
  sparse_generator_exists has_rational_scaling M' (filter_mul_step g M e + j * good_dim M V) (E 1 R) (reindex_family_via_equiv_structure_transfer_via_reindexing '' {τ : Fin j → triplet_structure g | ∀ i, τ i ∈ V'})
def second_main_implication_subvariety_transcendence_framework : Prop := product_structure_property → adjoin_closure_property → algebraic_group_decomposition → zilber_pink_proof → auxiliary_system_transfer
def approximation_descent : Prop := ∀ g M M' e R (V V' : Set (triplet_structure g)), OpSubgroupStructure g M → OpSubgroupStructure g M' → M ∣ M' → growth_param_conditions R → M' ≤ R → M' ^ (2 * g) ≤ R → e ≤ R →
  Sub M V → Sub M' V' → jet_universe_contains_special_set (lift_matrix_invariance g M) V' = V → relation_monotone_zero_level M' V' = relation_monotone_zero_level M V → sparse_generator_exists Set.univ M (good_dim M V) e V → nonvanishing_polynomial_condition_subvariety_transcendence_framework M' R V' →
  nonvanishing_polynomial_condition_subvariety_transcendence_framework M (E 1 R) V
def third_main_implication : Prop := algebraic_group_decomposition → zilber_pink_proof → subring_containment_property → approximation_descent
def iterate_covering_property : Prop := ∀ g M b (f : ℕ → ℕ), OpSubgroupStructure g M → polynomial_vanishing_implies_solution g M b → growth_param_conditions b → M ^ (2 * g) ≤ b → Monotone f → (∀ x, x ≤ f x) →
  (∀ e (V : Set (triplet_structure g)), Sub M V → sparse_generator_exists Set.univ M (good_dim M V) (e : ℕ) V → nonvanishing_polynomial_condition_subvariety_transcendence_framework M (f e) V) →
  ∀ δ, bounded_subvariety_property Set.univ g M δ ((fun e => E 1 (f e))^[b + 2] (δ + b + 1))
def lattice_element_comparison_property : Prop := (∀ g M δ, 0 < M → tag_of g ∣ M → OpSubgroupStructure g M ∧ polynomial_vanishing_implies_solution g M (entropy_bound_function M) ∧ bounded_subvariety_property has_rational_scaling g M δ (saturation_set g M δ 1)) ∧
  ∀ g M (C : ℕ → ℕ), OpSubgroupStructure g M → (∀ δ, bounded_subvariety_property Set.univ g M δ (C δ)) → bounded_finiteness_of_irreducible_components g M fun δ => C δ ^ 2
def goal_g : Prop := degree_growth_transfer → subring_containment_property → auxiliary_system_transfer → approximation_descent → iterate_covering_property → lattice_element_comparison_property → uniform_bounded_finiteness

end approximation_growth_bounds.U
