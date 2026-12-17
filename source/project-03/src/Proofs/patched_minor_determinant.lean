module
public import Proofs.admissible_structure
public import Proofs.patched_algebra_existence

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.char_zero_construction

open MvPolynomial descent_data_frobenius_lifting Matrix bounded_height_framework.graded_localization_algebra valuation_ring_division_transfer

def patched_minor_value {R K E : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : geometric_data_bundle R K g}
    {B : Type} [CommRing B] [Algebra R B] [Algebra B K] (π : framed_variety_data F B) (ι : E → F.base_type_2) (e : E)
    (a : Fin g) : B :=
  algebraMap R B (F.minor (Function.update π.base a (ι e))) * Ring.inverse (π.action_2 a)

def patched_minor_determinant_identity : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g) (B : Type)
    [CommRing B] [Algebra R B] [Algebra B K] (π : framed_variety_data F B), 0 < g → ∀ I : Fin g → F.base_type_2,
      (Matrix.of fun i a => patched_minor_value π id (I i) a).det = algebraMap R B (F.minor I)

def derivation_part_identity : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g) (B : Type)
    [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] (π : framed_variety_data F B) (f : F.Frame)
    (i : F.Member) (d : Derivation ℤ K K), algebraMap R K (F.jacobian f) ≠ 0 →
    (∀ j, d (algebraMap R K (F.frame f j)) = if i = j then algebraMap R K (F.jacobian f) else 0) →
      ∀ b : B, d (algebraMap B K b) = algebraMap B K ((π.comm_ring_polynomial_derivative_structure f).part i b)

def patch_coefficient_existence_patch_matrix_derivations_3 : Prop :=
  ∀ (R K E Θ : Type) [CommRing R] [Field K] [Algebra R K] [Fintype Θ] (g : ℕ)
    (F : geometric_data_bundle R K g) (ι : E → F.base_type_2) (Λ : lambda_data R E Θ g) (k : Type) [Field k]
    (ρ : F.extension_data_valuation_ring_integral_closure k) (h : R) (T : Type) [CommRing T] [Algebra ρ.Red T] [Algebra k T]
    [IsScalarTower k ρ.Red T] (P : patched_algebra_data ρ h T), 0 < g → h ≠ 0 → (∃ o, F.den o ∣ h) → char_zero_lambda_condition F ι Λ →
      ∃ c : lifted_frame_data P.to_lifted_data Λ, c.η = patched_minor_value P.patch ι

def patch_matrix_compatibility : Prop :=
  ∀ (R K E : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g)
    (ι : E → F.base_type_2) (k : Type) [Field k] (ρ : F.extension_data_valuation_ring_integral_closure k) (h h' : R) (T T' : Type)
    [CommRing T] [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] [CommRing T']
    [Algebra ρ.Red T'] [Algebra k T'] [IsScalarTower k ρ.Red T'] (P : patched_algebra_data ρ h T)
    (P' : patched_algebra_data ρ h' T') (φ : P.to_lifted_data.morphism_of_presentations P'.to_lifted_data) (e : E),
      φ.matrix *ᵥ (fun i => φ.map_coeff_addHom (P.to_lifted_data.polynomial_dual_number_geometry.base (patched_minor_value P.patch ι e i))) =
        fun i => P'.to_lifted_data.polynomial_dual_number_geometry.base (patched_minor_value P'.patch ι e i)

def patch_eigenvector_property : Prop :=
  ∀ (R K E : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g)
    (ι : E → F.base_type_2) (k : Type) [Field k] (ρ : F.extension_data_valuation_ring_integral_closure k) (h : R)
    (P : patched_algebra_data ρ h (FractionRing ρ.Red)) (Γ : P.to_lifted_data.polynomial_dual_number_geometry.graded_torsor_data),
    (letI := P.algebra; grading_scale_condition (𝒟 := P.polynomial_dual_number_geometry) Γ) → F.natural_number_field = 1 →
    ∀ (t : kˣ) (φ : P.to_lifted_data.grading_automorphism Γ t) (e : E),
      φ.matrix *ᵥ (fun i => φ.map_coeff_addHom (P.to_lifted_data.polynomial_dual_number_geometry.base (patched_minor_value P.patch ι e i))) =
        fun i => (t : k) • P.to_lifted_data.polynomial_dual_number_geometry.base (patched_minor_value P.patch ι e i)

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.char_zero_construction
