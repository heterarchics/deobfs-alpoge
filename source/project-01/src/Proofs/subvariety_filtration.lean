import Proofs.bounded_finiteness_property
import Proofs.iterated_power_tower
import Proofs.lie_slice_approximation

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.U
open matrix_quadratic_form_bounds Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

def fin_prod_equiv_pair (i : Fin j) (a : Fin g) : Fin (j * g) := finProdFinEquiv (i, a)
def trace_ball (τ : Fin j → valuation_ring_structure g) : valuation_ring_structure (j * g) := of fun a b =>
  if a.divNat = b.divNat then τ a.divNat a.modNat b.modNat else 0
def has_rational_scaling : Set ℂ := Set.range (Rat.cast : ℚ → ℂ)
abbrev Sub (M : ℕ) (W : Set (valuation_ring_structure g)) : Prop := is_irreducible_component_irreducible_component_dimension_3 (unrestricted_homogeneous_eval_set M) W
abbrev half_rank (M : ℕ) (W : Set (valuation_ring_structure g)) : ℕ := dim (unrestricted_homogeneous_eval_set M) W
abbrev rel_iff_char_equiv (M : ℕ) (W : Set (valuation_ring_structure g)) : ℤ := codimension_irreducible_component_dimension_3 (unrestricted_homogeneous_eval_set M) (stab_u g M) W
abbrev minimal_prime_with_measure (M : ℕ) (V W : Set (valuation_ring_structure g)) : Prop := is_maximal_irreducible_in (unrestricted_homogeneous_eval_set M) (stab_u g M) V W
def growth_parameters (g M : ℕ) : Prop := filtration_pair g M (all_valid_partitions_finset g M) ∧ galois_conjugation_condition g M
def bounded_subvariety_property (K : Set ℂ) (g M δ ω : ℕ) : Prop := ∀ V : Set (valuation_ring_structure g), coeff_bounded_radical_ideal K M δ V →
  {W | minimal_prime_with_measure M V W}.Finite ∧ {W | minimal_prime_with_measure M V W}.ncard ≤ ω ∧ ∀ W, minimal_prime_with_measure M V W → sparse_generator_exists Set.univ M (half_rank M W) ω W
def nonvanishing_polynomial_condition_subvariety_transcendence_framework (M D : ℕ) (V : Set (valuation_ring_structure g)) : Prop := ∃ Θ : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ, complex_structure_matrix Set.univ D Θ ∧
  (∃ τ ∈ V, eval (rational_theta_series M τ) Θ ≠ 0) ∧ ∀ W, Sub M W → W ⊆ V → rel_iff_char_equiv M W < rel_iff_char_equiv M V → ∀ τ ∈ W, eval (rational_theta_series M τ) Θ = 0
def graded_submodule_family (K : Subfield ℂ) (S : Set ℂ) (c r : ℕ) : Prop := ∀ n : ℕ,
  Module.Finite K ↥(Submodule.span K (insert 1 S) ^ n) ∧ Module.finrank K ↥(Submodule.span K (insert 1 S) ^ n) ≤ c * (n + 1) ^ r

def block_diagonal_algebra_hom : Prop := ∀ g j, (∀ τ : Fin j → valuation_ring_structure g, (∀ i, τ i ∈ symm_implies g) → trace_ball τ ∈ symm_implies (j * g) ∧
    ∀ M c, rational_theta_series M (trace_ball τ) c = ∏ i, rational_theta_series M (τ i) (c ∘ Sum.map (fin_prod_equiv_pair i) (fin_prod_equiv_pair i))) ∧
  (∃ φ : ∀ (R : Type) [CommRing R], (Fin j → real_matrix g R) →ₐ[R] real_matrix (j * g) R, (∀ (R : Type) [CommRing R],
      Function.Injective (φ R) ∧ ∀ A, subring_second_projection_condition (φ R A) ↔ ∀ i, subring_second_projection_condition (A i)) ∧ (∀ A, toR (φ ℚ A) = φ ℝ fun i => toR (A i)) ∧
    ∀ τ : Fin j → valuation_ring_structure g, (∀ i, τ i ∈ symm_implies g) → cast_to_complex (trace_ball τ) = φ ℝ fun i => cast_to_complex (τ i)) ∧
  ∀ γ : Fin j → multiplicative_submultiplicative g, ∃ γ' : multiplicative_submultiplicative (j * g), ∀ τ : Fin j → valuation_ring_structure g, (∀ i, τ i ∈ symm_implies g) →
    H_det_one γ'.1 (trace_ball τ) = trace_ball fun i => H_det_one (γ i).1 (τ i)
def ultrafilter_limit_structure_probabilistic_independence_bounds_2 : Prop := ∀ g j (𝔩 : Lie g) τ₀ (p : Fin j → valuation_ring_structure g), compatible_tau_lie 𝔩 τ₀ → (∀ i, p i ∈ shifted_set 𝔩 τ₀) →
  sd (trace_ball p) ≤ 4 * g ^ 2 + ∑ i, Module.finrank ℂ ↥(slice 𝔩 (p i) ⊓ slice (minimal_sub_object (p i)) (p i))
def product_sd_lower_bound : Prop := ∀ g j M (V : Set (valuation_ring_structure g)) (p : Fin j → valuation_ring_structure g) (k : ℕ), growth_parameters g M → Sub M V → (∀ i, p i ∈ V) →
  (∀ 𝔩 τ, compatible_tau_lie 𝔩 τ → V ⊆ orbit_action (stab_u g M) (shifted_set 𝔩 τ) → k ≤ ex_mem_degree_sum 𝔩 τ) →
  (∀ τ : Fin j → valuation_ring_structure g, (∀ i, τ i ∈ V) → trace_ball τ ∈ neighborhood_set_construction M (trace_ball p)) → j * k ≤ sd (trace_ball p)
def property_extension : Prop := ∀ g j M (W : Fin j → Set (valuation_ring_structure g)) (K : Subfield ℂ), growth_parameters g M → growth_parameters (j * g) M → Countable K → IsAlgClosed K →
  (∀ i, Sub M (W i)) → ∃ p : Fin j → valuation_ring_structure g, (∀ i, p i ∈ W i ∧ W i ⊆ F.implies_loc (symm_implies g) (rational_theta_series M) K (p i)) ∧
    (∀ τ : Fin j → valuation_ring_structure g, (∀ i, τ i ∈ W i) → trace_ball τ ∈ F.implies_loc (symm_implies (j * g)) (rational_theta_series M) K (trace_ball p)) ∧
    ∑ i, half_rank M (W i) ≤ half_rank M (F.implies_loc (symm_implies (j * g)) (rational_theta_series M) K (trace_ball p))
def fg_intersection_closed : Prop := ∀ g M ω R (W : Set (valuation_ring_structure g)), growth_parameters g M → growth_param_conditions R → M ^ (2 * g) ≤ R → ω ≤ R → Sub M W →
  sparse_generator_exists Set.univ M (half_rank M W) ω W → coeff_bounded_radical_ideal Set.univ M (E 1 R) W
def derivation_spanning_property : Prop := ∀ g j M μ δ ω R (V : Set (valuation_ring_structure g)), growth_parameters g M → growth_parameters (j * g) M → growth_param_conditions R → M ^ (2 * (j * g)) ≤ R → ω ≤ R →
  μ + 4 * g ^ 2 < j → Sub M V → bounded_subvariety_property has_rational_scaling (j * g) M δ ω →
  sparse_generator_exists has_rational_scaling M (μ + j * half_rank M V) δ (trace_ball '' {τ : Fin j → valuation_ring_structure g | ∀ i, τ i ∈ V}) → nonvanishing_polynomial_condition_subvariety_transcendence_framework M (E 2 R) V
def implication_to_submodule_condition : Prop := block_diagonal_algebra_hom → ultrafilter_limit_structure_probabilistic_independence_bounds_2 → product_sd_lower_bound → property_extension → fg_intersection_closed → derivation_spanning_property
def algebraic_group_decomposition : Prop := ∀ (K : Subfield ℂ) (S : Set ℂ) (c r e : ℕ), (∀ T : Finset ℂ, T.card ≤ r → graded_submodule_family K T 1 r) ∧ (graded_submodule_family K S c r →
  (∀ S' ⊆ S, graded_submodule_family K S' c r) ∧
  (∀ T : Finset ℂ, (∀ y ∈ T, ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ e ∧ P.eval y = 0 ∧
      ∀ k, P.coeff k ∈ Submodule.span K (insert 1 S) ^ e) → graded_submodule_family K (S ∪ T) (c * ((e + 1) ^ (r + 1)) ^ T.card) r) ∧
  (∀ T : Finset ℂ, (∀ y ∈ T, y ^ 4 ∈ Submodule.span K (insert 1 S) ^ e * Submodule.span K (T : Set ℂ)) →
    graded_submodule_family K (S ∪ T) (c * 4 ^ T.card * (e + 1) ^ r) r) ∧
  ∀ y : Fin (r + 1) → ℂ, (∀ i, y i ∈ Submodule.span K (insert 1 S) ^ e) → ∃ P : MvPolynomial (Fin (r + 1)) K, P ≠ 0 ∧
    P.totalDegree ≤ (r + 1) * (c * ((r + 1) * e + 1) ^ r) ∧ aeval y P = 0)
def zilber_pink_proof : Prop := ∀ g M M', 0 < M' → 2 ∣ M → M ∣ M' → (∀ c : extended_index_type_sieve_bilinear_intersection_axioms g M, ∃ c' : extended_index_type_sieve_bilinear_intersection_axioms g M', ∀ τ, rational_theta_series M τ c = rational_theta_series M' τ c') ∧
  ∀ x : extended_index_type_sieve_bilinear_intersection_axioms g M', ∃ (k : (fin_g_coproduct g → Fin 2) → ℕ) (a : (fin_g_coproduct g → Fin 2) → extended_index_type_sieve_bilinear_intersection_axioms g M') (b : (fin_g_coproduct g → Fin 2) → extended_index_type_sieve_bilinear_intersection_axioms g M), ∀ τ ∈ symm_implies g,
    2 ^ g * rational_theta_series M' τ x ^ 4 = ∑ m, epsilon_M M' ^ k m * (rational_theta_series M' τ (a m) * rational_theta_series M τ (b m) ^ 3)
def uniform_bounded_property : Prop := ∀ g M M' (V : Set (valuation_ring_structure g)), growth_parameters g M → growth_parameters g M' → M ∣ M' → Sub M V → ∃ V', Sub M' V' ∧
  orbit_action (stab_u g M) V' = V ∧ half_rank M' V' = half_rank M V ∧ rel_iff_char_equiv M' V' = rel_iff_char_equiv M V
def level_raising_implies_lift : Prop := zilber_pink_proof → uniform_bounded_property
def main_conjecture_implies_product_sd_lower_bound : Prop := block_diagonal_algebra_hom → product_sd_lower_bound
def main_conjecture_implies_slice_dimension_bound : Prop := block_diagonal_algebra_hom → ultrafilter_limit_structure_probabilistic_independence_bounds_2
def main_conjecture_implies_subvariety_existence_approximation_germ_main : Prop := block_diagonal_algebra_hom → property_extension
def sigma_fst_U (g M e : ℕ) : ℕ := M ^ (2 * g) * (e + 1) ^ (M ^ (2 * g) + 2)
def coefficient_nonvanishing : Prop := ∀ g j M M' e R (V V' : Set (valuation_ring_structure g)), growth_parameters g M → growth_parameters g M' → growth_parameters (j * g) M' → M ∣ M' → growth_param_conditions R → j ≤ R → M' ≤ R →
  M' ^ (2 * g) ≤ R → sigma_fst_U g M e ≤ R → Sub M V → Sub M' V' → orbit_action (stab_u g M) V' = V → sparse_generator_exists Set.univ M (half_rank M V) e V →
  sparse_generator_exists has_rational_scaling M' (sigma_fst_U g M e + j * half_rank M V) (E 1 R) (trace_ball '' {τ : Fin j → valuation_ring_structure g | ∀ i, τ i ∈ V'})
def theorem_main_implication_3 : Prop := block_diagonal_algebra_hom → property_extension → algebraic_group_decomposition → zilber_pink_proof → coefficient_nonvanishing
def approximation_descent : Prop := ∀ g M M' e R (V V' : Set (valuation_ring_structure g)), growth_parameters g M → growth_parameters g M' → M ∣ M' → growth_param_conditions R → M' ≤ R → M' ^ (2 * g) ≤ R → e ≤ R →
  Sub M V → Sub M' V' → orbit_action (stab_u g M) V' = V → rel_iff_char_equiv M' V' = rel_iff_char_equiv M V → sparse_generator_exists Set.univ M (half_rank M V) e V → nonvanishing_polynomial_condition_subvariety_transcendence_framework M' R V' →
  nonvanishing_polynomial_condition_subvariety_transcendence_framework M (E 1 R) V
def third_main_implication : Prop := algebraic_group_decomposition → zilber_pink_proof → uniform_bounded_property → approximation_descent
def homogenize_polynomial_ideal : Prop := ∀ g M b (f : ℕ → ℕ), growth_parameters g M → polynomial_vanishing_implies_solution g M b → growth_param_conditions b → M ^ (2 * g) ≤ b → Monotone f → (∀ x, x ≤ f x) →
  (∀ e (V : Set (valuation_ring_structure g)), Sub M V → sparse_generator_exists Set.univ M (half_rank M V) (e : ℕ) V → nonvanishing_polynomial_condition_subvariety_transcendence_framework M (f e) V) →
  ∀ δ, bounded_subvariety_property Set.univ g M δ ((fun e => E 1 (f e))^[b + 2] (δ + b + 1))
def final_conclusion_subvariety_transcendence_framework : Prop := (∀ g M δ, 0 < M → tag_of g ∣ M → growth_parameters g M ∧ polynomial_vanishing_implies_solution g M (sum_lo_sq_times M) ∧ bounded_subvariety_property has_rational_scaling g M δ (product_finite_type g M δ 1)) ∧
  ∀ g M (C : ℕ → ℕ), growth_parameters g M → (∀ δ, bounded_subvariety_property Set.univ g M δ (C δ)) → bounded_finiteness_property_approximation_growth_bounds g M fun δ => C δ ^ 2
def final_contradiction : Prop := derivation_spanning_property → uniform_bounded_property → coefficient_nonvanishing → approximation_descent → homogenize_polynomial_ideal → final_conclusion_subvariety_transcendence_framework → uniform_bounded_finiteness

end approximation_growth_bounds.U
