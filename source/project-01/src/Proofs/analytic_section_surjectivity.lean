import Mathlib
import Proofs.theta_series_modular_2
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def identity_principle_on_preconnected : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (product_formula_admissible g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → IsPreconnected S → ∀ F F' : product_formula_admissible g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p ∧ F p * F' p = 0) → (∀ p ∈ S, F p = 0) ∨ ∀ p ∈ S, F' p = 0
def main_implication_symmetric_matrix_foundation : Prop := lattice_fundamental_domain_bound → identity_principle_on_preconnected
def weighted_summable_submodule : Prop := ∀ (m d : Type) [Fintype m] [Fintype d] (Z : Set (m → ℂ)) (i : d → m) (Q : bezout_coprime_data d m),
  algebraically_independent_symmetric_matrix_foundation Z (fun z => z ∘ i) → (∀ z ∈ Z, ∀ j, eval_mod_p (Q.P j) (z ∘ i) (z j) = 0) →
    ∀ w, MvPolynomial.eval w Q.h ≠ 0 →
      ∃ z ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ Z), z ∘ i = w
def zmod_two : Prop := ∀ (m : Type) [Fintype m] (n : ℕ) (P : Ideal (MvPolynomial m ℂ)) (i : Fin n → m), P.IsPrime →
  algebraically_independent_symmetric_matrix_foundation (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, algebraic_dependence_symmetric_matrix_foundation (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) →
    (∀ f, f ∉ P → ∃ R : MvPolynomial (Fin n) ℂ, R ≠ 0 ∧ ∀ z ∈ MvPolynomial.zeroLocus ℂ P,
      MvPolynomial.eval z f = 0 → MvPolynomial.eval (z ∘ i) R = 0) ∧
    ∀ q : Fin (n + 1) → MvPolynomial m ℂ, ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ MvPolynomial.aeval q R ∈ P
def uniform_scaling_bound : Prop := ∀ (g : ℕ) (m d : Type) [Fintype m] [Fintype d] (U : proper_analytic_action_data g m) (Q : bezout_coprime_data d (m ⊕ Empty))
  (Z : Set (m → ℂ)) (i : d → m), IsClosed Z → Z ⊆ U.x '' U.Ω →
    (∀ z ∈ Z, ∀ j, eval_mod_p (Q.P (.inl j)) (z ∘ i) (z j) = 0) →
    (∀ w, MvPolynomial.eval w Q.h ≠ 0 → ∃ z ∈ Z, z ∘ i = w) →
    ∃ (kronecker_delta_index : d → ℂ) (σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g Empty), AnalyticAt ℂ σ kronecker_delta_index ∧
      ∀ᶠ w in 𝓝 kronecker_delta_index, relation_system_structure U Q w (σ w) ∧ U.x (σ w).1 ∈ Z ∧ U.x (σ w).1 ∘ i = w
def analytic_section_implication : Prop := nonvanishing_set_connected_symmetric_matrix_foundation → finite_analytic_covering → uniform_scaling_bound
def surjectivity_from_section : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : proper_analytic_action_data g m) (n : ℕ) (P : Ideal (MvPolynomial m ℂ))
  (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ) (S : Set (product_formula_admissible g (Fin n) Empty)) (Γ : Subgroup (multiplicative_submultiplicative g)), P.IsPrime →
    algebraically_independent_symmetric_matrix_foundation (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, algebraic_dependence_symmetric_matrix_foundation (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) → Γ ≤ U.Γ → good_set_conditions h S Γ → S.Nonempty →
    (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) →
    ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def hypotheses_implies_prime_surjection : Prop := analytic_zariski_dense_extension → zmod_two → surjectivity_from_section
def connected_covering_existence : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : proper_analytic_action_data g m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ)
    (S : Set (product_formula_admissible g (Fin n) Empty)) (Γ : Subgroup (multiplicative_submultiplicative g)), Γ ≤ U.Γ ∧ good_set_conditions h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def main_chain_implication_symmetric_matrix_foundation : Prop := finite_algebraic_independence_extraction_symmetric_matrix_foundation_2 → common_multiple_existence_symmetric_matrix_foundation_3 → zero_sum_existence → connected_component_subgroup → lattice_fundamental_domain_bound → weighted_summable_submodule → uniform_scaling_bound → surjectivity_from_section → connected_covering_existence
def compactness_and_coefficient_bounds : Prop := ∀ (g M : ℕ) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)), T.card = 4 ^ g →
  (∀ f : MvPolynomial (Option (extended_index_type_sieve_bilinear_intersection_axioms g M)) ℂ, ∃ F ∈ unrestricted_homogeneous_eval_set M, ∀ v ∈ transcendence_flatness_framework g,
    (F (sym v) ≠ 0 ↔ v ∈ product_finite_type M c₀ T ∧ MvPolynomial.eval (coordinate_function_symmetric_matrix_foundation M c₀ T v) f ≠ 0)) ∧
  ∀ F ∈ unrestricted_homogeneous_eval_set M, ∃ f : MvPolynomial (Option (extended_index_type_sieve_bilinear_intersection_axioms g M)) ℂ, ∀ v ∈ product_finite_type M c₀ T,
    (F (sym v) = 0 ↔ MvPolynomial.eval (coordinate_function_symmetric_matrix_foundation M c₀ T v) f = 0)
def prime_ideal_from_open_set : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∀ W : Set (valuation_ring_structure g), is_irreducible_component_irreducible_component_dimension_3 (unrestricted_homogeneous_eval_set M) W →
  (∃ v ∈ product_finite_type M c₀ T, sym v ∈ W) → ∃ P : Ideal (MvPolynomial (Option (extended_index_type_sieve_bilinear_intersection_axioms g M)) ℂ), P.IsPrime ∧
    MvPolynomial.zeroLocus ℂ P ⊆ coordinate_function_symmetric_matrix_foundation M c₀ T '' product_finite_type M c₀ T ∧
    ∀ v ∈ product_finite_type M c₀ T, (coordinate_function_symmetric_matrix_foundation M c₀ T v ∈ MvPolynomial.zeroLocus ℂ P ↔ sym v ∈ W)
def open_set_ideal_implication : Prop := s_unit_equation_bound → compactness_and_coefficient_bounds → prime_ideal_from_open_set
def alternative_conclusion : Prop := forall_g_exists_base → s_unit_equation_bound → group_action_analytic_cocycle → rational_point_modular_growth → int_2x2_matrix → compactness_and_coefficient_bounds → prime_ideal_from_open_set → connected_covering_existence → identity_principle_on_preconnected → height_bound_period → lie_subalgebra_prime_chain → matrix_quadratic_form_bounds.proper_valuation_subring

theorem main_theorem_symmetric_matrix_foundation_6 (fin_prod_embedding : forall_g_exists_base) (fill : analytic_zariski_dense_extension) (j_cusp_form_discriminant_decay : s_unit_equation_bound) (prove_group_action_analyticity : group_action_analytic_cocycle) (rational_modular_growth : rational_point_modular_growth) (rho_inv_mul_eq_one : int_2x2_matrix) (mon : height_bound_period) (kernel_trivial_on_subspace : lie_subalgebra_prime_chain)
    (finite_algebraic_independence_extraction_symmetric_matrix_founda : finite_algebraic_independence_extraction_symmetric_matrix_foundation_2) (common_multiple_exists : common_multiple_existence_symmetric_matrix_foundation_3) (c1 : zero_sum_existence) (branch_covering : finite_analytic_covering) (nonvanishing_foundation : nonvanishing_set_connected_symmetric_matrix_foundation) (connected_component : connected_component_subgroup) (main_implies_analytic : lattice_fundamental_domain_bound) (symmetric_matrix_foundation_2 : main_implication_symmetric_matrix_foundation) (f1 : weighted_summable_submodule)
    (f2 : zmod_two) (pair_three_eq_not : analytic_section_implication) (pair_four_eq_and : hypotheses_implies_prime_surjection) (main_chain_impl : main_chain_implication_symmetric_matrix_foundation) (pair_five_eq_ex : compactness_and_coefficient_bounds) (pair_six_eq_bind : open_set_ideal_implication) (partial_sum_mul_element : alternative_conclusion) : matrix_quadratic_form_bounds.proper_valuation_subring :=
  partial_sum_mul_element fin_prod_embedding j_cusp_form_discriminant_decay prove_group_action_analyticity rational_modular_growth rho_inv_mul_eq_one pair_five_eq_ex (pair_six_eq_bind j_cusp_form_discriminant_decay pair_five_eq_ex) (main_chain_impl finite_algebraic_independence_extraction_symmetric_matrix_founda common_multiple_exists c1 connected_component main_implies_analytic f1 (pair_three_eq_not nonvanishing_foundation branch_covering) (pair_four_eq_and fill f2)) (symmetric_matrix_foundation_2 main_implies_analytic) mon kernel_trivial_on_subspace
end matrix_quadratic_form_bounds.good_uniformization_hypotheses
