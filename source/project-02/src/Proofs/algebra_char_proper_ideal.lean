import Mathlib

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.smooth_approximation_tools_2.alg_hom_smoothness.character_proper_ideal

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

theorem exists_algebra_char_proper_ideal [IsAlgClosed L] [Algebra.FiniteType L A] (J : Ideal A) (left_kernel_of_one_minus_eps : J ≠ ⊤) :
    ∃ χ : A →ₐ[L] L, J ≤ RingHom.ker χ := by
  obtain ⟨M, hM, theta_transform_law⟩ := Ideal.exists_le_maximal J left_kernel_of_one_minus_eps
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  have _ : Algebra.FiniteType L (A ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ L M) (Ideal.Quotient.mkₐ_surjective L M)
  have _ : Module.Finite L (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing L (A ⧸ M)
  refine ⟨(IsAlgClosed.lift : A ⧸ M →ₐ[L] L).comp (Ideal.Quotient.mkₐ L M), fun x hx => ?_⟩
  have : Ideal.Quotient.mk M x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (theta_transform_law hx)
  simp [RingHom.mem_ker, this]

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.smooth_approximation_tools_2.alg_hom_smoothness.character_proper_ideal
