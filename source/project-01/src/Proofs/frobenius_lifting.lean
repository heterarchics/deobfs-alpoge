module
public import Proofs.cone_frobenius_lifting

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {σ A : Type} [CommRing A] [Algebra k A]

private theorem aeval_constant_coeff_commutes_descent_data_frobenius_lifting (y : σ → WittVector p A) (G : MvPolynomial σ ℤ) :
    aeval (fun l => (y l).coeff 0) (map (Int.castRingHom k) G) =
      WittVector.constantCoeff (aeval y G) := by
  have : ((aeval fun l => (y l).coeff 0 : MvPolynomial σ k →ₐ[k] A) : _ →+* A).comp
      (map (Int.castRingHom k)) = WittVector.constantCoeff.comp (aeval y).toRingHom :=
    ringHom_ext (fun r => by simp) fun i => by simp [WittVector.constantCoeff_apply]
  exact RingHom.congr_fun this G

theorem lifting_from_preliminary_holds : lifting_from_preliminary := by
  intro hW p _ k _ _ 𝒞 J 𝒮 𝒜 ρ A _ _ y hy left_kernel_of_one_minus_eps
  let ξ : 𝒮.Base →+* WittVector p A := ρ.toBase.liftOfSurjective ρ.frame_integral_ring_hom_surjective
    ⟨(aeval y).toRingHom, fun G hG => by
      rw [ρ.ker_eq_ideal] at hG
      exact hy G hG⟩
  have hξ (G) : ξ (ρ.toBase G) = aeval y G := RingHom.liftOfSurjective_comp_apply _ _ _ G
  have existence_of_differentiable_determinant_function : RingHom.ker ρ.alg_hom ≤
      RingHom.ker (aeval fun l => (y l).coeff 0 : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] A) := by
    rw [ρ.kernel_eq_ideal_map]
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun F hF => ?_) fun G hG => left_kernel_of_one_minus_eps G hG
    simp [RingHom.mem_ker, aeval_constant_coeff_commutes_descent_data_frobenius_lifting, hy F hF]
  let x : 𝒮.Red →ₐ[k] A := ρ.alg_hom.liftOfSurjective ρ.surjective_lift_x
    (aeval fun l => (y l).coeff 0) fun G hG => existence_of_differentiable_determinant_function hG
  have hx (G) : x (ρ.alg_hom G) = aeval (fun l => (y l).coeff 0) G :=
    AlgHom.liftOfSurjective_apply _ _ _ _ G
  have h_main_bound_3 (G) : x (𝒮.red (ρ.toBase G)) = (aeval y G).coeff 0 := by
    rw [ρ.red_map_eq, hx, aeval_constant_coeff_commutes_descent_data_frobenius_lifting, WittVector.constantCoeff_apply]
  have hcomp : WittVector.constantCoeff.comp ξ = (x : 𝒮.Red →+* A).comp 𝒮.red := by
    ext a
    obtain ⟨G, rfl⟩ := ρ.frame_integral_ring_hom_surjective a
    rw [RingHom.comp_apply, RingHom.comp_apply, hξ, WittVector.constantCoeff_apply]
    exact (h_main_bound_3 G).symm
  refine ⟨x, fun a => (ξ a).coeff 1, ?_, fun l => by simp [hx], h_main_bound_3, fun G => by simp only [hξ]⟩
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  have : CharP A p := charP_of_injective_algebraMap' k p
  rw [← hcomp]
  exact (hW p A).comp ξ

end bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting
