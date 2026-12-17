module
public import Proofs.modular_form_slash_action

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 diophantine_approximation_height_bounds UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

namespace permuted_evaluation_vanishing

noncomputable def permuted_ring_hom_eval {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (σ : ℂ ≃+* ℂ) (u : Equiv.Perm ι)
    (x : ℍ × ℂ) (j : ι ⊕ Fin 2) : ℂ :=
  σ (generators_with_eisenstein k g (Sum.map (⇑u⁻¹) id j) x)

theorem aeval_permuted_ring_hom_commutes {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (σ : ℂ ≃+* ℂ) (u : Equiv.Perm ι)
    (x : ℍ × ℂ) (P : MvPolynomial (ι ⊕ Fin 2) ℂ) :
    MvPolynomial.aeval (permuted_ring_hom_eval k g σ u x) P =
      σ (MvPolynomial.aeval (generators_with_eisenstein k g)
        (MvPolynomial.rename (Sum.map (⇑u⁻¹) id) (P.map (σ.symm : ℂ →+* ℂ))) x) := by
  have key : (MvPolynomial.aeval (permuted_ring_hom_eval k g σ u x) : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] ℂ).toRingHom =
      (σ : ℂ →+* ℂ).comp ((Pi.evalRingHom (fun _ : ℍ × ℂ => ℂ) x).comp
        ((MvPolynomial.aeval (generators_with_eisenstein k g)).toRingHom.comp
          ((MvPolynomial.rename (Sum.map (⇑u⁻¹) id)).toRingHom.comp
            (MvPolynomial.map (σ.symm : ℂ →+* ℂ))))) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp
    · intro j
      simp [permuted_ring_hom_eval]
  exact congrArg (fun F : MvPolynomial (ι ⊕ Fin 2) ℂ →+* ℂ => F P) key

theorem vanishing_preserved_under_permutation_automorphism (h_e_le_t : weakly_holomorphic_q_expansion) {N : ℕ} {ι : Type} [Fintype ι] {k : ι → ℕ}
    {g : ∀ i, ModularForm (Gamma N) (k i)} {σ : ℂ ≃+* ℂ} {u : Equiv.Perm ι} (x : ℍ × ℂ) (hN : 1 ≤ N)
    (hk : ∀ i, k (u i) = k i)
    (hcoeff : ∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m)
    {P : MvPolynomial (ι ⊕ Fin 2) ℂ} (hP : MvPolynomial.aeval (generators_with_eisenstein k fun i => g i) P = 0) :
    MvPolynomial.aeval (permuted_ring_hom_eval k (fun i => g i) σ u x) P = 0 := by
  have hk' : ∀ i, k (u⁻¹ i) = k i := fun i => by
    simpa using (hk (u⁻¹ i)).symm
  have hg : ∀ a b, a = b → ∀ m, (qExpansion N (g a)).coeff m = (qExpansion N (g b)).coeff m := by
    rintro a b rfl m
    rfl
  have h_log_height_coeff : ∀ i m, σ.symm ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u⁻¹ i))).coeff m := by
    intro i m
    rw [RingEquiv.symm_apply_eq, hcoeff]
    exact hg _ _ (by simp) m
  have h := h_e_le_t N ι k g σ.symm u⁻¹ hN hk' h_log_height_coeff P hP
  rw [aeval_permuted_ring_hom_commutes]
  rw [h]
  simp

end permuted_evaluation_vanishing

open permuted_evaluation_vanishing in
theorem permuted_eval_is_ring_hom : permuted_evaluation_vanishing := by
  intro h_e_le_t N ι _ k g σ u τ μ hN hk hcoeff
  set enumeration_map := generators_with_eisenstein k fun i => g i
  let Φ : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (permuted_ring_hom_eval k (fun i => g i) σ u (τ, μ))
  have hA : adjoin_generators_subalgebra k (fun i => g i) = (MvPolynomial.aeval enumeration_map).range :=
    Algebra.adjoin_range_eq_range_aeval ℂ enumeration_map
  let f : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] adjoin_generators_subalgebra k (fun i => g i) :=
    (Subalgebra.equivOfEq _ _ hA).symm.toAlgHom.comp (MvPolynomial.aeval enumeration_map).rangeRestrict
  have hf : Function.Surjective f :=
    (Subalgebra.equivOfEq _ _ hA).symm.surjective.comp (MvPolynomial.aeval enumeration_map).rangeRestrict_surjective
  have complex_sign_to_zmod2 : ∀ P, (f P : ℍ × ℂ → ℂ) = MvPolynomial.aeval enumeration_map P := fun P => rfl
  have existence_of_differentiable_determinant_function : RingHom.ker f.toRingHom ≤ RingHom.ker Φ.toRingHom := by
    intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    have h0 : MvPolynomial.aeval enumeration_map P = 0 := by
      rw [← complex_sign_to_zmod2]
      exact congrArg Subtype.val hP
    exact vanishing_preserved_under_permutation_automorphism h_e_le_t (τ, μ) hN hk hcoeff h0
  let ψ := AlgHom.liftOfSurjective f hf Φ existence_of_differentiable_determinant_function
  have hgen : ∀ j, ψ (generator_in_subalgebra_modular_forms_eisenstein_galois k (fun i => g i) j) = permuted_ring_hom_eval k (fun i => g i) σ u (τ, μ) j := by
    intro j
    have he : generator_in_subalgebra_modular_forms_eisenstein_galois k (fun i => g i) j = f (MvPolynomial.X j) := by
      apply Subtype.ext
      rw [complex_sign_to_zmod2]
      simp [generator_in_subalgebra_modular_forms_eisenstein_galois, enumeration_map]
    rw [he, AlgHom.liftOfSurjective_apply]
    simp [Φ]
  refine ⟨ψ, fun i => ?_, ?_, ?_⟩
  · rw [hgen]; simp [permuted_ring_hom_eval, generators_with_eisenstein, slash_weight_k]
  · rw [hgen]; simp [permuted_ring_hom_eval, generators_with_eisenstein, slash_weight_k]
  · rw [hgen]; simp [permuted_ring_hom_eval, generators_with_eisenstein, slash_weight_k]

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
