import Proofs.empty_module_27
import Proofs.theta_series_quadratic_forms
import Proofs.matrix_quadratic_forms_bound

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K bounded_height_framework.gaussian_theta_transformations MvPolynomial multivariable_power_series_bounds

def special_point_set (g M : ℕ) : Set (derivation_rank_kernel_structure g M → ℂ) :=
  {p | ∃ τ, symmetric_positive_definite_imag τ ∧ ∃ c : ℂ, c ≠ 0 ∧ p = c • theta_series_zero_linear_term M τ}

def degree_bound_matrix_quadratic_forms (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + 2 * 12 ^ (4 * (g + 1).factorial * g) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) + (g + 2) ^ 2

noncomputable def multivariate_power_series_matrix_quadratic_forms {K : Type} [CommRing K] {g : ℕ} (M : ℕ) (ζ : K) (b : derivation_rank_kernel_structure g M) :
    MvPowerSeries (Sym2 (Fin g)) K := fun d =>
  ∑ v ∈ Fintype.piFinset fun _ : Fin g => Finset.Icc (-d.degree : ℤ) d.degree with
    (∀ i, (M : ℤ) ∣ v i - (b.1 i : ℕ)) ∧ ∀ i j, d s(i, j) = (v i + v j).natAbs ^ 2,
      ζ ^ ((∑ i, v i * (b.2 i : ℕ)) % M ^ 2).toNat

def vanishing_characterization_matrix_quadratic_forms_2 : Prop := ∀ g M : ℕ, def_factorial_power_bound g ≤ M → 4 ∣ M → ∀ p : derivation_rank_kernel_structure g M → ℂ, p ∈ special_point_set g M ↔
  (∃ χ, covering_condition_matrix_quadratic_forms_2 χ ∧ ∀ c, p (χ c) ≠ 0) ∧ ∀ G : MvPolynomial _ ℂ, G.IsHomogeneous (complexity_bound_B (degree_bound_matrix_quadratic_forms g M)) →
    (∀ q ∈ special_point_set g M, eval q G = 0) → eval p G = 0

def vanishing_coefficient_criterion_matrix_quadratic_forms_2 : Prop := ∀ g M : ℕ, def_factorial_power_bound g ≤ M → 4 ∣ M → ∀ (k : ℕ) (G : MvPolynomial (derivation_rank_kernel_structure g M) ℂ),
  G.IsHomogeneous k → ((∀ q ∈ special_point_set g M, eval q G = 0) ↔ ∀ d : _ →₀ ℕ, d.degree ≤ degree_bound_matrix_quadratic_forms g M ^ 3 * k →
    MvPowerSeries.coeff d (aeval (multivariate_power_series_matrix_quadratic_forms M (ex (2 / M ^ 2))) G) = 0)

def field_embedding_factorization_matrix_quadratic_forms_2 : Prop := ∀ g M : ℕ, def_factorial_power_bound g ≤ M → 4 ∣ M → ∀ (K : Type) [Field K] (i s : K →+* ℂ),
  (∃ ζ : K, IsPrimitiveRoot ζ (M ^ 2)) → ∃ (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ),
    (∀ c, ε c ^ M = 1) ∧ ∀ y : derivation_rank_kernel_structure g M → K, i ∘ y ∈ special_point_set g M →
      ∃ q ∈ special_point_set g M, ∀ c, s (y c) = ε c * q (σ c)

def _root_.multivariable_power_series_bounds.System.system_compactness_condition {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B) (χ : γ → ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ≠ 0) ∧ ∀ ξ ∈ X.reduced, (∀ c, δ * ‖X.value s ξ‖ ≤ ‖X.value s ξ (χ c)‖) → ξ ∈ K

end matrix_quadratic_forms
