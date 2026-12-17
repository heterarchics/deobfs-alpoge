module

public import Proofs.rep_invariants_laplace
public import Proofs.galois_spectrum_summability

@[expose] public section

namespace spectral_character_approximation.representation_invariants

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem smoothness_multiplicative {φ φ' : (L ≃ₐ[K] L) → ℂ} {m m' : ℕ} {f g : ℂ → ℂ} (hf : is_laplace_transform_type φ m f)
    (hg : is_laplace_transform_type φ' m' g) : is_laplace_transform_type (φ + φ') (m + m') (f * g) := by
  refine ⟨hf.1.mul hg.1, fun s hs => ?_⟩
  have h := spectral_character_approximation.galois_l_function.full_series_linear_in_coefficients (Finset.univ : Finset (Fin 2)) (fun _ => (1 : ℂ)) ![φ, φ'] hs
  simp only [Fin.sum_univ_two, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have bound_add_diophantine_approximation_bounds_7 : (φ + φ') = fun x => φ x + φ' x := rfl
  rw [Pi.mul_apply, hf.2 s hs, hg.2 s hs, bound_add_diophantine_approximation_bounds_7, h, Complex.exp_add, pow_add]
  ring

end

end spectral_character_approximation.representation_invariants
