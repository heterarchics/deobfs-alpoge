import Mathlib.NumberTheory.Height.NumberField
import Proofs.torsion_vanishing_descent

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

open NumberField Height Matrix Module

variable {g : ℕ}

noncomputable def theta_series_with_characteristic (Ω : Matrix (Fin g) (Fin g) ℂ) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) :
    ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + (c.1 i : ℂ) / 8) ⬝ᵥ
    (Ω *ᵥ (fun i => n i + (c.1 i : ℂ) / 8) + fun i => (c.2 i : ℂ) / 4)))

def theta_series_is_kappa_times_periodic (H : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ (L : intermediate_field_Q_galois_scheme_definitions) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), theta_series_with_characteristic Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ H ∧ mulHeight y ≤ H

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms

theorem existence_surjective_lift_with_discrete_kernel {K : intermediate_field_Q_galois_scheme_definitions} (X : proper_integral_group_obj K) (σ : K →+* ℂ) :
    ∃ (U : _) (t : Fin (topological_krull_dim X) → _) (u : _ →+ points_over_algebra X σ),
      coordinate_chart_differentiability_structure (U := U) t u := by
  obtain ⟨c⟩ := uniformization_conjecture_etale_derivations_galois_spectrum_3 K ⟨X.X, X.grp, X.proper, X.integral⟩
  obtain ⟨u, h⟩ := c.exp σ
  exact ⟨c.U, c.t, u, h.1, h.2, h.3, h.4⟩

end matrix_quadratic_forms

end
