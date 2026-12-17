module
public import Proofs.gaussian_theta_kernel_transfer

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ} {L : Type} [Field L]

private theorem eval2Hom_zero_iff_eval_map_zero (j : L →+* ℂ)
    (f : derivation_rank_kernel_structure g M → (Fin g → ℂ) → ℂ) (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp j) f P = 0 ↔
      ∀ z, eval (fun c => f c z) (P.map j) = 0 := by
  rw [funext_iff]
  refine forall_congr' fun z => ?_
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp j) f P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp j) = j := RingHom.ext fun _ => rfl
  rw [h3] at h2
  rw [MvPolynomial.eval_map]
  exact Iff.of_eq (congrArg (· = 0) h2)

theorem trivial_reflexive_eq : transfer_equivalence := by
  intro g M L _ i s φ τ τ' σ ε hφ hrel
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ((φ : ℂ →+* ℂ)).comp i = s := RingHom.ext hφ
  refine ⟨?_, ?_⟩
  · ext P
    simp only [extended_vanishing_ideal, evaluation_ideal_gaussian_theta_transformations_4, RingHom.mem_ker]
    rw [eval2Hom_zero_iff_eval_map_zero, eval2Hom_zero_iff_eval_map_zero, hrel, MvPolynomial.map_map,
      map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
    rfl
  · intro y infinite_place_coefficient_data κ₁ h0 h1
    funext c
    have hc := congrFun h1 c
    rw [h0] at hc
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, hφ] at hc ⊢
    rw [hc]
    ring

end bounded_height_framework_2.gaussian_theta_transformations
