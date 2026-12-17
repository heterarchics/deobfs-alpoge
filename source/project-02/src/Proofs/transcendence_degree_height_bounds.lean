import Proofs.diophantine_approximation_conditions
import Proofs.schmidt_frame_properties

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open MvPolynomial Module reduced_basis_valuation special_subvariety_dynamical_conjectures scheme_height_bounds
open scheme_height_bounds.binary_tree (valuation_to_absolute_value_valuation_norm_height_bounds)
open scoped Classical

def height_bound_odd_even_split : Prop := ∀ (σ : dual_algebraic_closure_Q →+* ℂ) (r m n N : ℕ) (y : ℕ → dual_algebraic_closure_Q), consistency_structure r y → nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 r (σ ∘ y) (m + 1) n N →
  log_height_with_one (fun i : Fin r => y (2 * i + 1)) ≤ log_height_with_one (fun i : Fin r => y (2 * i)) +
    ht (fun i : Fin (2 * r) => y i) / (m + 1) + (N + 2).factorial

def dependent_height_comparison_bound : Prop := ∀ (P : Type) [has_nat_size P] (I J : P → Type) [∀ π, Finite (I π)] [∀ π, Finite (J π)]
  (R : ∀ π, (I π ⊕ J π → ℂ) → Prop) (m : P → ℕ), uniform_measure_bound I → uniform_measure_bound J → bundle_section_predicate (fun π => I π ⊕ J π) R → admissible_growth m →
  ∃ C : P → ℝ, admissible_growth C ∧ ∀ π, (∀ (L : Subfield ℂ) (τ : ℂ), transcendental_extension_setup L τ → ∀ s ≠ 0, ∀ t ≠ 0, R π (Sum.elim s t) →
    logarithmic_supremum L τ t ≤ logarithmic_supremum L τ s) → ∀ (σ : dual_algebraic_closure_Q →+* ℂ), ∀ s ≠ 0, ∀ t ≠ 0, R π (σ ∘ Sum.elim s t) →
      log_height_with_one t ≤ log_height_with_one s + ht (Sum.elim s t) / (m π + 1) + C π

def log_height_bounds_2 : Prop := ∀ (κ : Type) [Finite κ] (p : MvPolynomial (Option κ) ℤ) (σ : dual_algebraic_closure_Q →+* ℂ) (a : κ → dual_algebraic_closure_Q)
  (y : dual_algebraic_closure_Q) (t : ℂ), aeval (fun o : Option κ => o.elim y a) p = 0 →
  aeval (fun o : Option κ => o.elim t (σ ∘ a)) p ≠ 0 → ht ![y] ≤ (mv_poly_size p + 1) ^ 2 * (ht a + 1) ∧
    main_approximation_theorem.universally_over_number_fields fun F _ _ _ => (∀ j, is_rational_over F (a j)) → ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ mv_poly_size p ∧
      Polynomial.aeval y q = 0

def parametric_property_wrapper_transcendence_main_implications (p : ∀ (P : Type) [has_nat_size P] (V κ : P → Type) [∀ π, Finite (κ π)] (_ : ∀ π, κ π → V π),
    (∀ π, (V π → ℂ) → Prop) → Prop) : Prop := ∀ (P : Type) [has_nat_size P] (V κ : P → Type) [∀ π, Finite (κ π)]
  (a : ∀ π, κ π → V π) (R : ∀ π, (V π → ℂ) → Prop), uniform_measure_bound κ → bundle_section_predicate V R → (∀ π, thin_condition (a π) (R π)) → p P V κ a R

def height_and_minimal_polynomial_bound : Prop := parametric_property_wrapper_transcendence_main_implications fun P _ V _ _ a R => ∀ (I : P → Type) [∀ π, Finite (I π)] S, indexed_compatible_family V I S →
  ∃ c : P → ℕ, admissible_growth c ∧ ∀ π (σ : dual_algebraic_closure_Q →+* ℂ) (y : V π → dual_algebraic_closure_Q) v, R π (σ ∘ y) →
    ht (S π ⟨dual_algebraic_closure_Q, y, v⟩) ≤ c π * (ht (y ∘ a π) + 1) ∧ main_approximation_theorem.universally_over_number_fields fun F _ _ _ => (∀ j, is_rational_over F (y (a π j))) → ∀ i,
      ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ c π ∧ Polynomial.aeval (show dual_algebraic_closure_Q from S π ⟨dual_algebraic_closure_Q, y, v⟩ i) q = 0

def nonarchimedean_log_bound : Prop := parametric_property_wrapper_transcendence_main_implications fun P _ V _ _ a R => ∀ f, grid_index_type V f → ∃ C : P → ℝ, admissible_growth C ∧
  ∀ π (σ : dual_algebraic_closure_Q →+* ℂ) (y : V π → dual_algebraic_closure_Q), R π (σ ∘ y) → main_approximation_theorem.universally_over_number_fields fun F _ _ _ => (∀ j, is_rational_over F (y (a π j))) →
    ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (C π * (ht (y ∘ a π) + 1)) ∧
      ∀ v : AbsoluteValue dual_algebraic_closure_Q ℝ, IsNonarchimedean v → v M * f π ⟨dual_algebraic_closure_Q, y, v⟩ ≤ 1

def transcendence_height_bounds : Prop := parametric_property_wrapper_transcendence_main_implications fun P _ V _ _ a R => ∀ f (ε : P → ℝ), is_log_ratio_of_suprema V f → (admissible_growth fun π => (ε π)⁻¹) →
  ∃ C : P → ℝ, admissible_growth C ∧ ∀ π, 0 < ε π → (∀ (L : Subfield ℂ) (τ : ℂ), transcendental_extension_setup L τ → ∀ x, R π x →
    0 ≤ step_mean fun b : ring_hom_data L τ => f π ⟨ℂ, x, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩) → ∀ (σ : dual_algebraic_closure_Q →+* ℂ) (y : V π → dual_algebraic_closure_Q), R π (σ ∘ y) →
      main_approximation_theorem.universally_over_number_fields fun E _ _ _ => ∀ T : Ext E, (∀ v, is_rational_over E (y v)) → matrix_step_function_data_structure.finite_support_adelic_weight T (fun v => f π ⟨dual_algebraic_closure_Q, y, v⟩) ∧
        -(finrank ℚ E * (ε π * ht (y ∘ a π) + C π)) ≤ T.sum_phi fun v => f π ⟨dual_algebraic_closure_Q, y, v⟩

def main_implication_chain_1_prop : Prop := binary_tree.divisor_class_properties → binary_tree.Integral → integral_dependence_axioms → main_dichotomy_transcendence_main_implications
def main_implication_chain_2_prop : Prop := main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → matrix_step_function_data_structure.adelic_height_axioms → integral_dependence_axioms → height_bound_odd_even_split
def main_implication_chain_3_prop : Prop := main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → complexity_class_exists → forcing_relation_axioms → definable_complex_functions_axioms → uniform_bound_existence_transcendence_main_implications_3 → integral_dependence_axioms → height_bound_odd_even_split → dependent_height_comparison_bound
def log_height_coefficient : Prop := main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → matrix_step_function_data_structure.adelic_height_axioms → log_height_bounds_2
def implication_chain_b_valuation_norm_height_bounds : Prop := main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → matrix_step_function_data_structure.prime_sum_bounded_measurable → forcing_relation_axioms → definable_complex_functions_axioms → braid_monodromy_data → log_height_bounds_2 → height_and_minimal_polynomial_bound
def cone_lift_transfer_2 : Prop := main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → binary_tree.bounded_height_root_condition_valuation_norm_height_bounds → measurable_function_class → height_and_minimal_polynomial_bound → nonarchimedean_log_bound
def lift_preserves_property_d_prop : Prop := combined_axioms_bundle → main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → matrix_step_function_data_structure.adelic_height_axioms → forcing_relation_axioms → definable_complex_functions_axioms → measurable_function_class → dependent_height_comparison_bound →
  height_and_minimal_polynomial_bound → transcendence_height_bounds

end bounded_height_framework.algebraic_independence_bounding
