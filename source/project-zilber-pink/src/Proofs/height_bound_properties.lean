module
public import Proofs.minimal_form_height_bounds
public import Proofs.bounded_log_height
public import Proofs.height_bound_conjecture_4
public import Proofs.height_bound_k_ge_13
public import Proofs.number_field_bound
public import Proofs.bounded_solution_height

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio.uniform_filtration_lift_structure

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def height_bound_multidimensional (C : ℕ → ℕ) : Prop :=
  ∀ δ : ℕ, 2 ≤ δ → ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : homogeneous_form_data F δ)
    (x : Fin (δ ^ j) → Fin 2 → F), pairwise_independent x → (∀ i, f.has_degenerate_orbit (x i)) →
      non_unit_prime_height_sum x ≤ (C δ : ℝ) * ((δ ^ j : ℕ) : ℝ) * j * f.size

def log_height_bound_height_bound_framework_5 (C : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ (F : Type) [Field F] [NumberField F] (f : homogeneous_form_data F δ) (x : Fin 2 → F),
    f.has_degenerate_orbit x → logHeight x ≤ (C δ : ℝ) * f.size

def discriminant_log_bound_height_bound_framework_5 (C : ℕ → ℕ) : Prop :=
  ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ →
      log |(discr F : ℝ)| ≤ (C d : ℝ) * J

def bounded_height_element_count_height_bound_framework_5 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def quadratic_form_height_inequality (C : ℕ → ℕ) : Prop :=
  ∀ k, 13 ≤ k → ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F), pairwise_independent x →
    log_height_one_sum x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (permuted_cross_product_inverse x) - non_unit_prime_height_sum x) +
      10 * k ^ 2 * non_unit_prime_height_sum x + (C k : ℝ) * finrank ℚ F

def existence_large_height_configuration (n : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : homogeneous_form_data F δ),
    f.sub_equiv_mapped_inductive → (finrank ℚ F : ℝ) ≤ 1 / ((n δ : ℝ) + 1) * f.size → ∀ u : Fin k → Fin 2 → F,
      (∀ i, f.has_degenerate_orbit (u i)) → (∀ s, pairwise_independent (choice f u s)) →
        ∃ s, 1 / ((n δ : ℝ) + 1) * k ^ 4 * f.size ≤ log_height_one_sum (choice f u s)

def transcendence_degree_bound_height_bound_framework_5 (n : ℕ → ℕ) : Prop :=
  ∀ δ, 2 ≤ δ → ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : homogeneous_form_data F δ),
    minimal_size_form f → (finrank ℚ F : ℝ) ≤ 1 / ((n δ : ℝ) + 1) * f.size → ∀ u : Fin k → Fin 2 → F,
      (∀ i, f.has_degenerate_orbit (u i)) → (∀ s, pairwise_independent (choice f u s)) →
        ∃ s, 1 / ((n δ : ℝ) + 1) * k ^ 4 * f.size ≤ log_height_one_sum (choice f u s)

def multivariate_nonvanishing_property (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ δ, 1 ≤ δ → ∀ k E e, e ≤ E → ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, weighted_homogeneous_height_conjectures_and_cross_ratio G e →
    ∀ (F : Type) [Field F] [NumberField F] (f : homogeneous_form_data F δ), ¬ f.bounded_degenerate_points (B δ k E) → ∃ u : Fin k → Fin 2 → F,
      (∀ i, f.has_degenerate_orbit (u i)) ∧ ∀ s, pairwise_independent (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0

def explicit_bound_formula_height_bound_framework_5 (B : ℕ → ℕ → ℕ) (δ d : ℕ) : ℕ := 2 * δ + 3 + ∑ d' ∈ Finset.range (d + 1), B δ d'

def bound_bootstrap_property_height_bound_framework_5_2 : Prop :=
  ∀ B : ℕ → ℕ → ℕ, (∀ δ, 2 ≤ δ → ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : homogeneous_form_data F δ, f.sub_equiv_mapped_inductive → f.bounded_degenerate_points (B δ d)) →
  ∀ δ, 2 ≤ δ → ∀ d (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : homogeneous_form_data F δ, f.bounded_degenerate_points (explicit_bound_formula_height_bound_framework_5 B δ d)

def bound_increment_property_height_bound_framework_5_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ),
    (∀ δ, 2 ≤ δ → ∀ f : homogeneous_form_data F δ, minimal_size_form f → f.bounded_degenerate_points (B δ)) →
      ∀ δ, 2 ≤ δ → ∀ f : homogeneous_form_data F δ, f.bounded_degenerate_points (B δ + 2)

def height_bound_with_discriminant_height_bound_framework_5 (E C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k, 4 ≤ k → ∀ d n, ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ), e ≤ E k d n ∧ weighted_homogeneous_height_conjectures_and_cross_ratio G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, pairwise_independent x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (permuted_cross_product_inverse x) ≤ non_unit_prime_height_sum x + 1 / ((n : ℝ) + 1) * log_height_one_sum x + log |(discr F : ℝ)| +
          (C k d n : ℝ)

def height_bound_multiplicative_discriminant (E C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k, 4 ≤ k → ∀ d n, ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ), e ≤ E k d n ∧ weighted_homogeneous_height_conjectures_and_cross_ratio G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, pairwise_independent x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (permuted_cross_product_inverse x) ≤ non_unit_prime_height_sum x + 1 / ((n : ℝ) + 1) * log_height_one_sum x +
          (C k d n : ℝ) * (1 + log |(discr F : ℝ)|)

end bounded_height_framework.height_conjectures_and_cross_ratio.uniform_filtration_lift_structure
