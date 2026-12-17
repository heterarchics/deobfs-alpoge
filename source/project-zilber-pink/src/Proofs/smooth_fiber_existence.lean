import Proofs.diophantine_approximation_props
import Proofs.bounded_integer_valuation
import Proofs.analytic_relation_lift
import Proofs.approximation_data_main
import Proofs.symmetric_matrix_coefficient_param
import Proofs.lie_algebra_approximation

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.C
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure MvPolynomial
open fast_growing_bounds_algebraic (A growth_param_conditions bounded_integral_element_bounded_integrality neighborhood_structure divisibility_structure fast_growing_structure fast_growing_extends_ackermann iterate_99)
open fast_growing_bounds_algebraic.analytic_diophantine_approximation (V bounded_strip_region)
open matrix_quadratic_form_bounds (triplet_structure)
open approximation_growth_bounds (re_im_in_power_of_W bounded_degree_property_approximation_growth_bounds complex_valued_function)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def main_existence_statement_analytic_covering : Prop := ∀ g r a M b R, approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds (g + 1) M b → b ≤ R → g + r + a ≤ R → ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
  (L : List (zero_count_main.bracket_structure I)) (Y : (I → ℝ) → triplet_structure (g + r)) (z : (I → ℝ) → V a) (s : complex_valued_function I), Fintype.card I ≤ A 9 R ∧ bounded_degree_property_approximation_growth_bounds L 20 (A 9 R) ∧
  fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_relation_lift_and_torus.cartan_matrix_condition L z (A 9 R) ∧ (Function.Injective fun t => (Y t, z t)) ∧ (∀ t, Y t ∈ theta_series_lie_algebra.extended_siegel_domain g r ∧ s t ≠ 0) ∧
  (∀ p, good_triples_height.is_bounded_matrix p → ∀ w ∈ bounded_strip_region a, ∃ t, Y t = p ∧ z t = w) ∧ (∀ i j, re_im_in_power_of_W L (A 9 R) fun t => Y t i j) ∧
  ∀ k, re_im_in_power_of_W L (A 9 R) fun t => s t * theta_series_lie_algebra.co M (Y t) k
def parametrized_smooth_fiber_existence {g : ℕ} (r M : ℕ) (B : augmented_filter_structure g) {κ : Type} (θ : vec_2 B.D.n ℝ → κ → ℂ) (𝔉 : vec_2 B.D.n ℝ → Prop) (n c : ℕ) : Prop :=
  ∀ (e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ) (T : Finset (B.P r)) (v : B.P r → ι → ℤ) (f : β → MvPolynomial (theta_series_lie_algebra.coefficient_sum_type g r M × κ) ℂ)
    (Q : L → MvPolynomial (ι ⊕ theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n) ℂ), 0 < e → e ≤ n → Fintype.card ι ≤ n → 1 ≤ Y →
    (∀ k, approximation_growth_bounds.complex_structure_matrix Set.univ n (f k)) → (∀ l, (Q l).totalDegree ≤ n) →
    (∀ p ∈ T, good_triples_height.is_bounded_matrix p.1 ∧ 𝔉 p.2 ∧ (∀ k, eval (slice_by_index (theta_series_lie_algebra.co M) θ p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (to_lex_ordering p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
    c * Y ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ (x : ℂ → B.P r) (d : ℂ → ι → ℂ), is_good_embedding_p_adic_galois_framework x ∧ matrix_quadratic_form_bounds.smooth_decay_condition d ∧ x 0 = p ∧
      (d 0 = fun i => (v p' i : ℂ)) ∧ matrix_quadratic_form_bounds.is_algebraically_dependent 1 d ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1,
        (∀ k, eval (slice_by_index (theta_series_lie_algebra.co M) θ (x t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (to_lex_ordering (x t))) (Q l) = 0
def definable_lattice_transfer : Prop := ∀ g r (B : augmented_filter_structure g) (μ : ℕ × ℕ), ∃ (L : Type) (Q : L → MvPolynomial (automorphic_transfer_framework.N.separating_model_data B r ⊕ theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n) ℂ),
  (∀ l, (Q l).totalDegree ≤ (μ.1 + μ.2 + 2) * 3) ∧ ∀ d, ∀ x ∈ B.X r, (∀ l, eval (Sum.elim d (to_lex_ordering x)) (Q l) = 0) ↔ automorphic_transfer_framework.N.respects_quadratic_scaling μ d x
variable (F : ℕ → ℕ) (S : zeta_measure_structure)
def parametrized_smooth_fiber_instance : Prop := ∀ g M, good_triples_height.OpSubgroupStructure 6 g M → ∀ r (B : augmented_filter_structure g) R, good_triples_height.size_bound_condition_good_triples_height g r M R → bounded_integral_element_bounded_integrality B.D R → parametrized_smooth_fiber_existence r M B ((S.C B.D).θ M) (divisibility_structure B.D R) R (F R)
def valuation_bound_prop : Prop := (∀ (D D' E : data_bundle_almost_complex_lattice_automorphic) e R y y', transfer_structure_congruence.is_product_embedding (E := E) e → bounded_integral_element_bounded_integrality D R → bounded_integral_element_bounded_integrality D' R → divisibility_structure D R y → divisibility_structure D' R y' → divisibility_structure E (F R) (transfer_structure_congruence.probability_x e y y')) ∧
  ∀ g (D : data_bundle_almost_complex_lattice_automorphic) ρ π R (τ : triplet_structure g), transfer_structure_congruence.is_valid_representation_pair D ρ π → g ≤ R → bounded_integral_element_bounded_integrality D R → (∀ i, neighborhood_structure R (ρ (Pi.single i 1))) → matrix_quadratic_form_bounds.hermite_reduction_conditions (1 / R) τ →
    divisibility_structure D (F R) (π τ)
def scaled_integer_point_existence : Prop := ∀ g r (B : augmented_filter_structure g) R, g + r ≤ R → basis_good_condition B R → ∀ (N : ℕ) (l : B.L r) p, 1 ≤ N → theta_series_lie_algebra.bounded_element_condition (1 / R) p.1 → divisibility_structure B.D R p.2 →
  good_sequence_properties l p → spectral_gap_data l N → ∃ v, automorphic_transfer_framework.N.quaternion_structure l (F R * N ^ F R) v
def main_conjunction_implication : Prop := theta_series_lie_algebra.lie_algebra_dual_basis_bound → almost_complex_lattice_automorphic.F.gram_matrix_determinant → fast_growing_structure F → fast_growing_bounds_algebraic.self_referential_property F → valuation_bound_prop F → scaled_integer_point_existence (iterate_99 F)
def smooth_fiber_implication : Prop := main_existence_statement_analytic_covering → fast_growing_extends_ackermann F → fast_growing_bounds_algebraic.analytic_diophantine_approximation.main_statement_univ F → fast_growing_bounds_algebraic.approximation_data_main.joint_property_prop F S → parametrized_smooth_fiber_instance (iterate_99 F) S
def central_finiteness_implies_main : Prop := definable_lattice_transfer → fast_growing_structure F → parametrized_smooth_fiber_instance F S → valuation_bound_prop F → scaled_integer_point_existence F → analytic_continuation_at_level_six (iterate_99 F) S ∧ main_conclusion_prop_diophantine_approximation_bounds_8 (iterate_99 F) S
end diophantine_approximation_bounds_7.C
