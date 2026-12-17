module

public import Proofs.rep_invariants_laplace
public import Proofs.euler_product_convergence

@[expose] public section

namespace spectral_character_approximation.representation_invariants

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem arthin_lindelof_type_meromorphic_continuation [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (hP : ∀ v, local_factor_frobenius_data ρ v (P v)) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (H_product_rule : ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
        (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants)) :
    is_laplace_transform_type (rep_character_value ρ) (Module.finrank ℂ ρ.invariants) f := by
  refine ⟨hf, fun s hs => ?_⟩
  have h2 := (H_product_rule s hs).unique (galois_l_function.artin_l_function_euler_product_convergence ρ P hP hs)
  have kernel_nonzero_2 : (s - 1) ^ Module.finrank ℂ ρ.invariants ≠ 0 := by
    refine pow_ne_zero _ (sub_ne_zero.mpr fun h => ?_)
    rw [h] at hs
    simp at hs
  rwa [div_eq_iff kernel_nonzero_2] at h2

end

end spectral_character_approximation.representation_invariants
