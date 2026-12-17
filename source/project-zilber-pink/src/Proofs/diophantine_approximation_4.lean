import Proofs.bessel_inequality_setup

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H
open MvPolynomial W V K
open algebraic_closure_elimination (combined_structural_conditions_analytic_coordinate_subalgebra)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)

structure structure_approximation_data (D : data_bundle_almost_complex_lattice_automorphic) {r : ℕ} (w : ℕ) (z : vec_2 D.n ℝ → Fin r → ℂ) (G : vec_2 D.n ℝ → ℂ) (Q : ℕ) (B : ℝ) (A : Fin (derivation_as_end D + 1) → Fin r → ℂ)
    (q : Fin (derivation_as_end D) → MvPolynomial (Fin (derivation_as_end D)) combined_structural_conditions_analytic_coordinate_subalgebra) (d : ℂ) : Prop where
  d0 : d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions B d ∧ (Q : ℝ) ≤ B
  lin : symmetric_matrix_def z A ∧ (∀ j i, A j i ∈ algebraic_closure_Q_in_C) ∧ ∀ j, structure_ambient_group_axioms D.X B 1 (sc_from_ack_two z A · j) z
  downward_map : structure_ambient_group_axioms D.X B (w * (derivation_as_end D + 1) + 1) (fun y => d * G y) (sc_from_ack_two z A)
  three_way_shifted_sum : ∀ j, (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0
  theta_log_map : ∀ y, vector_entries_in_subalgebra D.X (fun x (o : Option _) => o.elim (G x) (z x)) y → G y ≠ 0 ∧ sc_from_ack_two z A y 0 ≠ 0 ∧ (∀ j, int_weight_to_lie (ratio_sequence (sc_from_ack_two z A y)) (q j) ≠ 0) ∧
    ∀ i, triangular_group_structure Q (ratio_sequence (sc_from_ack_two z A y)) (z y i / sc_from_ack_two z A y 0) ∧ auxiliary_structure_hypotheses_transcendence_flatness_framework q (ratio_sequence (sc_from_ack_two z A y)) B w (d * (z y i * sc_from_ack_two z A y 0 ^ (w * (derivation_as_end D + 1)) / G y))
def compactness_implies_independence : Prop := universal_tuple_predicate fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → transfer_structure_linear_algebra_transfer D M w z β lam ((Δ + 2) ^ c) B →
  ∃ Q A q d, structure_approximation_data D w z (fun y => lam * taylor_determinant D β (sc_from_ack_two z A) y ^ w) Q ((Δ + B + 2) ^ c) A q d
structure structure_morphism_data (D D' : data_bundle_almost_complex_lattice_automorphic) (β : Fin (derivation_as_end D) → vec_2 D.n ℂ) (β' : Fin (derivation_as_end D') → vec_2 D'.n ℂ) (π : vec_2 D'.n ℝ → vec_2 D.n ℝ) (J : vec_2 D'.n ℝ → ℂ)
    (L : ℕ) : Prop where
  on : Set.MapsTo π D'.X D.X ∧ Set.SurjOn π D'.X D.X
  jet_implies : (∀ y ∈ D'.X, J y ≠ 0) ∧ D'.smooth_decay_condition J ∧ ∀ f, D.smooth_decay_condition f → D'.smooth_decay_condition fun x => f (π x)
  wr : ∃ h : derivation_as_end D' = derivation_as_end D, ∀ s : vec_2 D.n ℝ → Fin (derivation_as_end D + 1) → ℂ, (∀ j, D.smooth_decay_condition (s · j)) → ∀ y ∈ D'.X,
    taylor_determinant D' β' (fun x j => s (π x) (j.cast (congrArg (· + 1) h))) y = J y * taylor_determinant D β s (π y)
  theta_specialization : ∀ M k f, D.symplectic_change_of_basis M k f → D'.symplectic_change_of_basis (M * L) k fun y => J y ^ k * f (π y)
def diophantine_approximation_transfer_polynomial_coefficient_bounds_approximation : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) (r r' M M' w w' : ℕ) (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) (Δ : ℕ) β β' lam h_poly_witness
  (B : ℝ) (L ν : ℕ), D.n ≤ n → D'.n ≤ n → M ≤ Δ → M' ≤ Δ → 0 ≤ B → 0 < L → 0 < ν →
  embedding_data_automorphic_transfer_framework D M w z Δ → embedding_data_automorphic_transfer_framework D' M' w' z' Δ → transfer_structure_linear_algebra_transfer D M w z β lam ((Δ + 2) ^ c) B → transfer_structure_linear_algebra_transfer D' M' w' z' β' h_poly_witness ((Δ + 2) ^ c) B →
  ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions ((Δ + B + Real.log (L * ν) + 2) ^ c) d ∧ ∀ π J, structure_morphism_data D D' β β' π J L → weight_pair_condition D'.X (fun y => z (π y)) z' ν → ∀ i,
    structure_ambient_group_axioms D'.X ((Δ + B + Real.log (L * ν) + 2) ^ c) w (fun y => d * (h_poly_witness ^ w / lam ^ w' * (J y ^ w * z (π y) i) ^ w')) z'
def main_implication_chain_polynomial_coefficient_bounds_approximation : Prop := m_def_5 → transfer_data_property → diophantine_approximation_transfer_polynomial_coefficient_bounds_approximation → comparison_with_auxiliary_multiplier

end almost_complex_lattice_automorphic.smoothness_elimination_density.H
