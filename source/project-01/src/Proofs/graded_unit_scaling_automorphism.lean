module
public import Proofs.kahler_differential_basis

public section

namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer

open DirectSum

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] (𝒜 : ℕ → Submodule k A)
  [GradedAlgebra 𝒜]

private noncomputable def graded_unit_scaling_alg_hom (u : kˣ) : A →ₐ[k] A :=
  (toAlgebra k (fun d => 𝒜 d) (fun d => (u : k) ^ d • (𝒜 d).subtype)
      (by simp)
      (fun {i j} a b => by
        simp [pow_add, smul_smul, mul_comm])).comp
    (decomposeAlgEquiv 𝒜).toAlgHom

private theorem graded_unit_scaling_action_on_piece (u : kˣ) {d : ℕ} {a : A} (ha : a ∈ 𝒜 d) :
    graded_unit_scaling_alg_hom 𝒜 u a = (u : k) ^ d • a := by
  simp only [graded_unit_scaling_alg_hom, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
    decomposeAlgEquiv_apply, decompose_of_mem 𝒜 ha, toAlgebra_apply]
  exact toSemiring_of (R := A) _ _ _ _ _

private theorem graded_unit_scaling_inverse (u : kˣ) (a : A) :
    graded_unit_scaling_alg_hom 𝒜 u⁻¹ (graded_unit_scaling_alg_hom 𝒜 u a) = a := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous a =>
    rw [graded_unit_scaling_action_on_piece 𝒜 u a.2, graded_unit_scaling_action_on_piece 𝒜 u⁻¹ (Submodule.smul_mem _ _ a.2), smul_smul,
      ← mul_pow, Units.inv_mul, one_pow, one_smul]
  | add a b ha hb => simp [ha, hb]

theorem graded_scaling_automorphism_extension_holds : graded_scaling_automorphism_extension := by
  intro k A L _ _ _ _ _ _ _ 𝒜 _ t
  have hs : Function.Injective ((algebraMap A L).comp (graded_unit_scaling_alg_hom 𝒜 t).toRingHom) :=
    (IsFractionRing.injective A L).comp (Function.LeftInverse.injective (graded_unit_scaling_inverse 𝒜 t))
  exact ⟨graded_unit_scaling_alg_hom 𝒜 t, IsFractionRing.lift hs, fun d a ha => graded_unit_scaling_action_on_piece 𝒜 t ha,
    fun a => IsFractionRing.lift_algebraMap hs a⟩

end bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer
