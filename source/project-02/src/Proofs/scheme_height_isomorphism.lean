import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

namespace scheme_height_iso

theorem scheme_height_isomorphism (hS : Scheme.scheme_data_bundle) (E K : Type) [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q]
    [Field K] [Algebra dual_algebraic_closure_Q K] (C : smooth_proper_integral_curve E) (j : C.field →+* K) (hj : canonical_submodule_pair C j)
    (σ : dual_algebraic_closure_Q →+* ℂ) :
    ∃ e : smooth_proper_integral_curve.padic_norm_bounds K σ ≃ smooth_proper_integral_curve.padic_norm_bounds C.field (σ.comp (algebraMap E dual_algebraic_closure_Q)),
      ∀ χ, (e χ).1 = χ.1.comp j := by
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra E K := ((algebraMap dual_algebraic_closure_Q K).comp (algebraMap E dual_algebraic_closure_Q)).toAlgebra
  have _ : IsScalarTower E dual_algebraic_closure_Q K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (hj.1 a).symm
  have _ : Algebra.IsAlgebraic ℚ dual_algebraic_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  have _ : Algebra.IsAlgebraic E dual_algebraic_closure_Q := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  have h_sum_elim_eq_2 : smooth_proper_integral_curve.purely_transcendental E C.field := (hS.feasible_set_def E C).1
  obtain ⟨h_push_eq, -, -⟩ := hS.pushout_preserves E C.field dual_algebraic_closure_Q K h_sum_elim_eq_2 inferInstance hj.2
  have _ := h_push_eq
  let _ : Algebra E ℂ := (σ.comp (algebraMap E dual_algebraic_closure_Q)).toAlgebra
  have back : ∀ ψ : smooth_proper_integral_curve.padic_norm_bounds C.field (σ.comp (algebraMap E dual_algebraic_closure_Q)),
      ∃ χ : K →+* ℂ, χ.comp (algebraMap dual_algebraic_closure_Q K) = σ ∧ χ.comp j = ψ.1 := by
    intro ψ
    have hc : ∀ a : E, ψ.1 (algebraMap E C.field a) = algebraMap E ℂ a :=
      fun a => congrArg (fun g : E →+* ℂ => g a) ψ.2
    let f : C.field →ₐ[E] ℂ := { ψ.1 with commutes' := hc }
    let g : dual_algebraic_closure_Q →ₐ[E] ℂ := { σ with commutes' := fun a => rfl }
    refine ⟨(Algebra.pushoutDesc K f g fun x y => mul_comm _ _).toRingHom, ?_, ?_⟩
    · ext a
      exact Algebra.pushoutDesc_right K f g (fun x y => mul_comm _ _) a
    · ext a
      exact Algebra.pushoutDesc_left K f g (fun x y => mul_comm _ _) a
  have inj : ∀ χ₁ χ₂ : K →+* ℂ, χ₁.comp (algebraMap dual_algebraic_closure_Q K) = χ₂.comp (algebraMap dual_algebraic_closure_Q K) →
      χ₁.comp j = χ₂.comp j → χ₁ = χ₂ := by
    intro χ₁ χ₂ h₁ h₂
    ext x
    have hx : x ∈ IntermediateField.adjoin dual_algebraic_closure_Q (Set.range j) := by
      rw [hj.2]; exact IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact congrArg (fun g : C.field →+* ℂ => g y) h₂
    | algebraMap a => exact congrArg (fun g : dual_algebraic_closure_Q →+* ℂ => g a) h₁
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  refine ⟨{ toFun := fun χ => ⟨χ.1.comp j, ?_⟩
            invFun := fun ψ => ⟨(back ψ).choose, (back ψ).choose_spec.1⟩
            left_inv := ?_
            right_inv := ?_ }, fun χ => rfl⟩
  · ext a
    change χ.1 (j (algebraMap E C.field a)) = σ (algebraMap E dual_algebraic_closure_Q a)
    rw [hj.1 a]
    exact congrArg (fun g : dual_algebraic_closure_Q →+* ℂ => g (algebraMap E dual_algebraic_closure_Q a)) χ.2
  · intro χ
    apply Subtype.ext
    exact inj _ _ ((back _).choose_spec.1.trans χ.2.symm) (back _).choose_spec.2
  · intro ψ
    apply Subtype.ext
    exact (back ψ).choose_spec.2

end scheme_height_iso

theorem scheme_height_iso : prop_scheme_implies_diophantine_approximation_main_8_2 := by
  intro hS E K _ _ _ _ _ _ C j hj σ m φ t
  obtain ⟨e, he⟩ := scheme_height_iso.scheme_height_isomorphism hS E K C j hj σ
  have key : ∀ T : ℂ,
      (∑' χ : {χ : smooth_proper_integral_curve.padic_norm_bounds K σ // χ.1 (j t) = T}, ‖χ.1.1 (j φ)‖ₑ ^ (2 / m : ℝ)) =
        ∑' ψ : {ψ : smooth_proper_integral_curve.padic_norm_bounds C.field (σ.comp (algebraMap E dual_algebraic_closure_Q)) // ψ.1 t = T},
          ‖ψ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
    intro T
    rw [← (e.subtypeEquiv (p := fun χ => χ.1 (j t) = T) (q := fun ψ => ψ.1 t = T)
      fun χ => by rw [he, RingHom.comp_apply]).tsum_eq]
    refine tsum_congr fun χ => ?_
    rw [Equiv.subtypeEquiv_apply, he, RingHom.comp_apply]
  simp only [smooth_proper_integral_curve.lindelof_integral]
  exact MeasureTheory.lintegral_congr fun T => key T

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
