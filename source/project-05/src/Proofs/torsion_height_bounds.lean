import Proofs.quadratic_form_lattice_matrix

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open NumberField Height Matrix Module Real

def height_bound_existence_matrix_quadratic_forms_4 (g M d D A : ℕ) : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (X : proper_integral_group_obj K) (S : Finset (height_one_spectrum_of_ring_of_integers K))
    (σ : K →+* ℂ) (U : _) (t : Fin (topological_krull_dim X) → _)
    (u : _ →+ points_over_algebra X σ), finrank ℚ K ≤ d → topological_krull_dim X = g →
      (∀ w ∉ S, torsion_fixed_by_automorphism X w) → coordinate_chart_differentiability_structure (U := U) t u →
    ∃ (L : intermediate_field_Q_galois_scheme_definitions) (_ : NumberField L) (z : height_data_structure_matrix_quadratic_forms (8 * g) M L)
      (N : Matrix _ (Fin (topological_krull_dim X)) ℂ) (R : Matrix _ _ ℂ),
      finrank ℚ L ≤ D ∧ (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : _ ⊕ Fin (8 * g) → ℤ, u (R *ᵥ fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ v, u v = 0 ↔ ∃ m : _ ⊕ Fin (8 * g) → ℤ, N *ᵥ v = fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def log_integral_estimates : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M →
  log_height_bound_matrix_quadratic_forms_4 (8 * g) M C → (∀ n ≤ D (g + M + d), C n ≤ A) →
    height_bound_existence_matrix_quadratic_forms_4 g M d (D (g + M + d)) (D (g + M + d) * A)

def torsion_point_height_bound_matrix_quadratic_forms (g M d k D A : ℕ) : Prop :=
  ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (X : proper_integral_group_obj K) (S : Finset (height_one_spectrum_of_ring_of_integers K))
    (σ : K →+* ℂ) (U : _) (t : Fin (topological_krull_dim X) → _)
    (u : _ →+ points_over_algebra X σ) (Ω N : Matrix (Fin (topological_krull_dim X)) (Fin (topological_krull_dim X)) ℂ),
      finrank ℚ K ≤ d → topological_krull_dim X = g →
    (∀ w ∉ S, torsion_fixed_by_automorphism X w) → coordinate_chart_differentiability_structure (U := U) t u → valid_kahler_potential Ω →
      N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (topological_krull_dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j =>
      (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (topological_krull_dim X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : intermediate_field_Q_galois_scheme_definitions) (_ : NumberField L) (z : height_data_structure_matrix_quadratic_forms (topological_krull_dim X) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ D ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def computable_torsion_degree_bound : Prop :=
  ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d k A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M → k ≠ 0 →
  log_height_bound_matrix_quadratic_forms_4 g M C → (∀ n ≤ D (g + M + d + k), C n ≤ A) →
    torsion_point_height_bound_matrix_quadratic_forms g M d k (D (g + M + d + k)) (D (g + M + d + k) * A)

def height_bound_exists_for_dim : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∃ D A, height_bound_existence_matrix_quadratic_forms_4 g M d D A

end matrix_quadratic_forms

end

namespace matrix_quadratic_forms

variable {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem height_bound_main_theorem_matrix_quadratic_forms (p : log_integral_estimates) (h : height_bound_family M C) : height_bound_exists_for_dim := fun g =>
  have ⟨_, _, p⟩ := p
  have ⟨a, b, c⟩ := h (8 * g)
  ⟨_, a, b, fun d => ⟨_, _, p g _ d _ _ a b c fun _ l =>
    Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩

end matrix_quadratic_forms
