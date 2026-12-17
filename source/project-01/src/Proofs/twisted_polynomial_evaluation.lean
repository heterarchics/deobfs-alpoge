module
public import Proofs.transcendence_basis_exterior

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial IsDedekindDomain NumberField

variable {g M : ℕ}

def zero_cocycle (hM : 0 < M) : derivation_rank_kernel_structure g M :=
  (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)

def normalized_evaluation {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (c : derivation_rank_kernel_structure g M) :
    intermediate_field_from_ratio hM ρ :=
  ⟨ρ (X c) / ρ (X (zero_cocycle hM)), IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩

def sum_over_coefficient_times_generator {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) {L' K' : Type} [Field L'] [Field K']
    [Algebra L' K'] [Algebra (intermediate_field_from_ratio hM ρ) K'] (a : derivation_rank_kernel_structure g M → L') : K' :=
  ∑ c, algebraMap L' K' (a c) * algebraMap (intermediate_field_from_ratio hM ρ) K' (normalized_evaluation hM ρ c)

def height_one_spectrum_integral_condition {L' K' : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K']
    {n : ℕ} (w' : HeightOneSpectrum (𝓞 L')) (u : Fin n → K') (O : ValuationSubring K') : Prop :=
  ∀ P : MvPolynomial (Fin n) L', aeval u P ∈ O ↔ ∀ d, w'.valuation L' (P.coeff d) ≤ 1

def evaluation_ideal_gaussian_theta_transformations_4 (L : Type) [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (M : ℕ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ) :
    Ideal (MvPolynomial (derivation_rank_kernel_structure g M) L) :=
  RingHom.ker (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    fun c z => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c))

def twisted_polynomial_eval {L : Type} [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) (z : Fin g → ℂ) : ℂ :=
  MvPolynomial.eval₂ s (fun c => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) P

open Classical in
def twisted_rational_eval {L : Type} [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (k : F) (z : Fin g → ℂ) : ℂ :=
  if h : ∃ PQ : MvPolynomial (derivation_rank_kernel_structure g M) L × MvPolynomial (derivation_rank_kernel_structure g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 then
    twisted_polynomial_eval s τ σ ε h.choose.1 z / twisted_polynomial_eval s τ σ ε h.choose.2 z
  else 0

def twisted_jacobian_determinant_eval {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F} (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g)
    (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (z : Fin g → ℂ) : ℂ :=
  twisted_rational_eval s τ σ ε ρ ((m.coeff : intermediate_field_from_ratio hM ρ) : F) z *
    (Matrix.of fun j k : Fin g =>
      fderiv ℂ (twisted_rational_eval s τ σ ε ρ ((m.coord j : intermediate_field_from_ratio hM ρ) : F)) z
        (Pi.single k 1)).det

end bounded_height_framework_2.gaussian_theta_transformations
