import Proofs.additive_spec_hom

namespace kz_exponential_property

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain galois_stabilizer_arithmetic
open scoped DualNumber Polynomial
variable {K F : intermediate_field_Q_galois_stabilizer_arithmetic}
section smooth_frame_approximation_height_bounds

open Classical in
noncomputable def ev {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure schematization_data {X : proper_integral_group_object_galois_stabilizer_arithmetic F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ tree_truncation_data X σ) : Prop where
  surj : Function.Surjective u
  gaussians_is_gaussian : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => ev (u z).additive_spec_hom_left_component V s) {z | ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).additive_spec_hom_left_component ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => ev (u z).additive_spec_hom_left_component U (t i)) (ContinuousLinearMap.id ℂ (I → ℂ)) 0

variable [NumberField F] [NumberField K]
end smooth_frame_approximation_height_bounds

variable [NumberField F]
end kz_exponential_property
