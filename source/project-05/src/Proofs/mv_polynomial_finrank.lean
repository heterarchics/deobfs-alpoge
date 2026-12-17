import Proofs.auxiliary_polynomial_height
import Proofs.height_algebra_map

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.jacobi_extension_height
open NumberField MvPolynomial

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

theorem mv_polynomial_finrank_scaling {ι τ : Type} [Finite ι] (f : ι → MvPolynomial τ k) :
    derivation_interpolation_data.polynomial_log_height (fun i => map (algebraMap k F) (f i)) =
      Module.finrank k F * derivation_interpolation_data.polynomial_log_height f := by
  have hinj : Function.Injective (algebraMap k F) := (algebraMap k F).injective
  let e : (Σ i, (map (algebraMap k F) (f i)).support) ≃ Σ i, (f i).support :=
    Equiv.sigmaCongrRight fun i =>
      Equiv.subtypeEquivRight fun m => by rw [support_map_of_injective _ hinj]
  have h : (fun p : Σ i, (map (algebraMap k F) (f i)).support =>
      (map (algebraMap k F) (f p.1)).coeff p.2) =
      (fun p : Σ i, (f i).support => algebraMap k F ((f p.1).coeff p.2)) ∘ e := by
    ext ⟨i, m⟩
    simp only [Function.comp_apply, coeff_map]
    rfl
  rw [derivation_interpolation_data.polynomial_log_height, derivation_interpolation_data.polynomial_log_height, h, Height.logHeight_comp_equiv, log_height_algebra_map_scaling_jacobi_extension_height]

end bounded_height_framework.height_bound_counting_lift.jacobi_extension_height
