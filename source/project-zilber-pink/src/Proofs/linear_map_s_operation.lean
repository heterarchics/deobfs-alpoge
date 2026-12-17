import Proofs.trace_valuation_height_bound
import Proofs.ring_hom_evaluation_commutes

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.number_field_height.height_bound_main_2
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices

namespace linear_map_s_operation

variable {F E γ σ : Type} [Field F] [Field E] [Algebra F E] [Fintype γ] [DecidableEq γ] [Fintype σ]
  [DecidableEq σ] {s r : ℕ} (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r))

omit [Fintype σ] [DecidableEq σ] in
theorem S_linear_map_commutes (π : E →ₗ[F] F) (c : γ → F) (t : Fin s → F) (ϑ : F) (w : γ ⊕ Fin s → E)
    (l : σ ⊕ Fin r) :
    π (𝒮.partial_derivative_log_ratio (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w l) =
      𝒮.partial_derivative_log_ratio c t ϑ (π ∘ w) l := by
  rw [ring_hom_evaluation_commutes.S_linear_in_z, ring_hom_evaluation_commutes.S_linear_in_z (z := π ∘ w), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (Pi.single k 1 : γ ⊕ Fin s → E) = algebraMap F E ∘ Pi.single k 1 := by
    funext k'
    simp [Pi.single_apply, apply_ite (algebraMap F E)]
  rw [h, ring_hom_evaluation_commutes.S_ring_hom_commutes_ring_hom_evaluation_commutes_2, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm,
    Function.comp_apply]

omit [DecidableEq σ] in
theorem S_preserved_under_linear_map (π : E →ₗ[F] F) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {c : γ → F} {t : Fin s → F}
    {ϑ : F} (w : γ → E)
    (h : 𝒮.pderivative_vanishing_condition ρ (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w) :
    𝒮.pderivative_vanishing_condition ρ c t ϑ (π ∘ w) := by
  intro i
  have h' := congrArg π (h i)
  rw [map_zero, map_sum] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.submodule_finite_support_basis (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) =
      fun l => (algebraMap F E).toIntAlgHom (𝒮.submodule_finite_support_basis c t ϑ l) :=
    funext fun l => ring_hom_evaluation_commutes.mv_polynomial_var_image_commutes_with_ring_hom 𝒮 _ c t ϑ l
  have hw : π ∘ Sum.elim w (0 : Fin s → E) = Sum.elim (π ∘ w) 0 := by
    funext k
    cases k <;> simp
  have hA : MvPolynomial.aeval (𝒮.submodule_finite_support_basis (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ))
      (pderiv l (ρ i)) = algebraMap F E (MvPolynomial.aeval (𝒮.submodule_finite_support_basis c t ϑ) (pderiv l (ρ i))) := by
    rw [hc]
    exact (MvPolynomial.comp_aeval_apply _ _ _).symm
  have hL : π (𝒮.partial_derivative_log_ratio (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim w 0) l) =
      𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (π ∘ w) 0) l := by
    rw [S_linear_map_commutes, hw]
  rw [hA, ring_hom_evaluation_commutes.mv_polynomial_var_image_commutes_with_ring_hom, ← mul_assoc ((algebraMap F E) _), ← map_mul, ← Algebra.smul_def,
    map_smul, hL, smul_eq_mul, mul_assoc]

end linear_map_s_operation

theorem linear_map_compatibility_property_instance : linear_map_s_operation := fun _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 ρ π c t ϑ =>
  ⟨fun w l => linear_map_s_operation.S_linear_map_commutes 𝒮 π c t ϑ w l, fun w h => linear_map_s_operation.S_preserved_under_linear_map 𝒮 π ρ w h⟩

end bounded_height_framework.diophantine_approximation_bounds.number_field_height.height_bound_main_2
