module
public import Proofs.transcendence_growth_bounds
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_height_bound_framework
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace aeval_option_coeq_lemmas

theorem aeval_option_elim_commutes_with_map {τ K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (t : τ → K) (θ : S)
    (H : MvPolynomial (Option τ) ℤ) :
    aeval t (map (aeval (R := ℤ) fun _ : Unit => θ).toRingHom
      (sumAlgEquiv ℤ τ Unit (rename (Equiv.optionEquivSumPUnit τ) H))) =
      aeval (fun o : Option τ => o.elim (θ : K) t) H := by
  have h : (aeval t).toRingHom.comp ((map (aeval (R := ℤ) fun _ : Unit => θ).toRingHom).comp
      ((sumAlgEquiv ℤ τ Unit).toRingEquiv.toRingHom.comp (rename (Equiv.optionEquivSumPUnit τ)).toRingHom)) =
      (aeval fun o : Option τ => o.elim (θ : K) t).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [sumAlgEquiv_C_inl]
    · intro o
      cases o <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact DFunLike.congr_fun h H

theorem aeval_unit_coeq {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (θ : S) (c : MvPolynomial Unit ℤ) :
    ((aeval fun _ : Unit => θ) c : K) = aeval (fun _ : Unit => (θ : K)) c := by
  have h : S.val.toRingHom.comp (aeval (R := ℤ) fun _ : Unit => θ).toRingHom = (aeval (R := ℤ) fun _ : Unit => (θ : K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp
  exact DFunLike.congr_fun h c

end aeval_option_coeq_lemmas

open aeval_option_coeq_lemmas in
theorem namespace_holds_transcendence_height_bound_framework : aeval_option_coeq_lemmas := by
  intro g K τ _ _ t θ ht hθ hsize
  classical
  obtain ⟨H, h_alg_indep_apply, h_second_component_11, h_nonneg_7⟩ := hsize
  have h_theta_maps_to_s : θ ∈ Subalgebra.algebraicClosure ℚ K := (Subalgebra.mem_algebraicClosure ℚ K).2 hθ
  have hS : AlgebraicIndependent (Subalgebra.algebraicClosure ℚ K) t := ht.subalgebraAlgebraicClosure
  obtain ⟨-, -, -, -, -, -, -, -, -, h_aeval_eq_8, -⟩ := bounded_poly_closure_properties_holds (Option τ) (τ ⊕ Unit) g g H H
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := bounded_poly_closure_properties_holds τ Unit g g 0 0
  have hb2 := h_aeval_eq_8 h_second_component_11 (Equiv.optionEquivSumPUnit τ)
  have h_coeff_vanishes_3 : sumAlgEquiv ℤ τ Unit (rename (Equiv.optionEquivSumPUnit τ) H) ≠ 0 := by
    intro h
    apply h_alg_indep_apply
    have h1 : rename (Equiv.optionEquivSumPUnit τ) H = 0 :=
      (sumAlgEquiv ℤ τ Unit).injective (h.trans (map_zero _).symm)
    exact rename_injective _ (Equiv.injective _) (h1.trans (map_zero _).symm)
  obtain ⟨m, hm⟩ := ne_zero_iff.1 h_coeff_vanishes_3
  have hQ : map (aeval (R := ℤ) fun _ : Unit => (⟨θ, h_theta_maps_to_s⟩ : Subalgebra.algebraicClosure ℚ K)).toRingHom
      (sumAlgEquiv ℤ τ Unit (rename (Equiv.optionEquivSumPUnit τ) H)) = 0 := by
    refine (injective_iff_map_eq_zero
      (aeval t : MvPolynomial τ (Subalgebra.algebraicClosure ℚ K) →ₐ[_] K)).1 hS _ ?_
    rw [aeval_option_elim_commutes_with_map]
    exact h_nonneg_7
  refine ⟨_, hm, hsum _ hb2 m, ?_⟩
  have h1 := congrArg (fun q : MvPolynomial τ (Subalgebra.algebraicClosure ℚ K) => q.coeff m) hQ
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  have h2 := congrArg Subtype.val h1
  exact (aeval_unit_coeq _ ⟨θ, h_theta_maps_to_s⟩ _).symm.trans h2

end bounded_height_framework.transcendence_height_bound_framework
