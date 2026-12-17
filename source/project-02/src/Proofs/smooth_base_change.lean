import Mathlib

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data.smooth_base_change_2

open Module
open scoped TensorProduct

theorem smooth_base_change_smooth_base_change_2 {R R' S S' : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
    [Algebra R R'] [Algebra R S] [Algebra R' S'] [Algebra R S'] [IsScalarTower R R' S'] {κ : Type}
    (b : Basis κ R S) (φ : S →ₐ[R] S') (hli : LinearIndependent R' (φ ∘ b))
    (homogeneous_submodule_as_span : Submodule.span R' (Set.range (φ ∘ b)) = ⊤) [Algebra.Smooth R S] : Algebra.Smooth R' S' := by
  let ψ : R' ⊗[R] S →ₐ[R'] S' :=
    Algebra.TensorProduct.lift (Algebra.ofId R' S') φ (fun _ _ => Commute.all _ _)
  let b' : Basis κ R' S' := Basis.mk hli (homogeneous_submodule_as_span ▸ le_rfl)
  let monomial_eval_polynomial_representation_degree : Basis κ R' (R' ⊗[R] S) := Algebra.TensorProduct.basis R' b
  have hψ : ∀ i, ψ (monomial_eval_polynomial_representation_degree i) = b' i := by
    intro i
    simp [ψ, monomial_eval_polynomial_representation_degree, b', Algebra.TensorProduct.basis_apply]
  have h_linear_map_2 : ψ.toLinearMap = (monomial_eval_polynomial_representation_degree.equiv b' (Equiv.refl κ)).toLinearMap :=
    monomial_eval_polynomial_representation_degree.ext fun i => by simp [hψ]
  have hbij : Function.Bijective ψ := by
    have h : (ψ : R' ⊗[R] S → S') = monomial_eval_polynomial_representation_degree.equiv b' (Equiv.refl κ) := by
      funext x
      exact LinearMap.congr_fun h_linear_map_2 x
    rw [h]
    exact (monomial_eval_polynomial_representation_degree.equiv b' (Equiv.refl κ)).bijective
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofBijective ψ hbij)

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data.smooth_base_change_2
