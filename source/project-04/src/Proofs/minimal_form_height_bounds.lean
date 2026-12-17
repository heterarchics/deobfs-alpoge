module
public import Proofs.nondegenerate_form_lift
public import Proofs.height_bound_conjecture_4
public import Proofs.height_bound_k_ge_13
public import Proofs.bounded_log_height
public import Proofs.number_field_bound
public import Proofs.bounded_solution_height

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def minimal_size_form {F : Type} [Field F] [NumberField F] {δ : ℕ} (f : coprime_homogeneous_pair F δ) : Prop :=
  f.gaussian_space_structure ∧ ∀ g M, f.frobenius_data_unitary_approximation_setup g M → g.gaussian_space_structure → f.size ≤ g.size

def height_bound_conjecture_height_conjectures_and_cross_ratio_2 : Prop :=
  ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), weighted_homogeneous_height_conjectures_and_cross_ratio G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, pairwise_independent x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (permuted_cross_product_inverse x) ≤ valuation_sum_height_conjectures_and_cross_ratio x + ε * injection_height_sum x + C * (1 + log |(discr F : ℝ)|)

def height_bound_implication_height_conjectures_and_cross_ratio : Prop := diophantine_approximation_height_bounds.uniform_linear_growth_bound → height_bound_conjecture_height_conjectures_and_cross_ratio_2

def minimal_form_height_lower_bound : Prop :=
  ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : coprime_homogeneous_pair F δ),
    minimal_size_form f → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.degenerate_orbit_condition (u i)) →
      (∀ s, pairwise_independent (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ injection_height_sum (choice f u s)

def bounded_degree_property_height_conjectures_and_cross_ratio (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ δ, 2 ≤ δ → ∃ B : ℕ, ∀ f : coprime_homogeneous_pair F δ, f.degenerate_orbit_count_bound B

def minimal_bounded_implies_bounded : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ δ, 2 ≤ δ → ∃ B : ℕ, ∀ f : coprime_homogeneous_pair F δ, minimal_size_form f → f.degenerate_orbit_count_bound B) → bounded_degree_property_height_conjectures_and_cross_ratio F

def main_conclusion_implication_height_conjectures_and_cross_ratio : Prop :=
  lift_nonvanishing → nondegenerate_scalar_invariance → nondegenerate_lift_preservation → bounded_nondegenerate_root_count_height_conjectures_and_cross_ratio_2 → height_bound_conjecture_height_conjectures_and_cross_ratio_2 → height_bound_for_k_ge_13 →
    minimal_bounded_implies_bounded → bounded_log_height_conjecture_height_conjectures_and_cross_ratio → number_field_bound → minimal_form_height_lower_bound → good_hypothesis → finite_bounded_height_elements →
      ∀ (F : Type) [Field F] [NumberField F], bounded_degree_property_height_conjectures_and_cross_ratio F

def minimal_form_height_implies_secondary_height : Prop := minimal_form_height_lower_bound → ultraproduct_transfer_framework

end bounded_height_framework.height_conjectures_and_cross_ratio
