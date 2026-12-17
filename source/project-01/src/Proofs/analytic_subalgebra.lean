import Mathlib
import Proofs.analytic_local_solutions
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

private theorem aeval_eval_commute_symmetric_matrix_foundation_3 {X ι : Type} (S : Subalgebra ℂ (X → ℂ)) (f : ι → S)
    (P : MvPolynomial ι ℂ) (x : X) :
    (MvPolynomial.aeval f P : S).1 x = MvPolynomial.eval (fun i => (f i).1 x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private def analytic_subalgebra_symmetric_matrix_foundation {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {d : Type}
    (D : Set E) (a : E → d → ℂ) (h0 : theta_nonvanishing_bound) : Subalgebra ℂ (D → ℂ) where
  carrier := {s | ∃ F : E → ℂ, AnalyticOnNhd ℂ F D ∧ algebraic_dependence_symmetric_matrix_foundation D a F ∧ ∀ w : D, s w = F w}
  mul_mem' := by
    rintro s t ⟨F, hF, bound_A_by_F, lift_upper_half_plane⟩ ⟨G, hG, aG, gb_result⟩
    exact ⟨fun w => F w * G w, hF.mul hG, ((h0 E d D a).2.2.1 F G bound_A_by_F aG).2,
      fun w => by simp [lift_upper_half_plane, gb_result]⟩
  add_mem' := by
    rintro s t ⟨F, hF, bound_A_by_F, lift_upper_half_plane⟩ ⟨G, hG, aG, gb_result⟩
    exact ⟨fun w => F w + G w, hF.add hG, ((h0 E d D a).2.2.1 F G bound_A_by_F aG).1,
      fun w => by simp [lift_upper_half_plane, gb_result]⟩
  algebraMap_mem' := by
    intro c
    refine ⟨fun _ => c, analyticOnNhd_const, ?_, fun w => rfl⟩
    simpa using (h0 E d D a).2.1 (MvPolynomial.C c)

private theorem analytic_subalgebra_no_zero_divisors {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {d : Type} {D : Set E} (a : E → d → ℂ) (h0 : theta_nonvanishing_bound) (hD : IsOpen D)
    (hc : IsPreconnected D) : NoZeroDivisors (analytic_subalgebra_symmetric_matrix_foundation D a h0) := by
  refine ⟨fun {s t} hst => ?_⟩
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  obtain ⟨hs, ht⟩ := kernel_nonzero
  obtain ⟨F, hF, -, lift_upper_half_plane⟩ := s.2
  obtain ⟨G, hG, -, gb_result⟩ := t.2
  obtain ⟨kronecker_delta_index, hw0⟩ : ∃ w : D, F w ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (Subtype.ext (funext fun w => by simp [lift_upper_half_plane, h]))
  have h_last_component_7 : G =ᶠ[𝓝 (kronecker_delta_index : E)] 0 := by
    filter_upwards [(hF kronecker_delta_index kronecker_delta_index.2).continuousAt.eventually_ne hw0, hD.mem_nhds kronecker_delta_index.2] with w h1 h2
    have H_product_rule := congrFun (congrArg Subtype.val hst) ⟨w, h2⟩
    simp only [Subalgebra.coe_mul, Pi.mul_apply, lift_upper_half_plane, gb_result, ZeroMemClass.coe_zero, Pi.zero_apply,
      mul_eq_zero] at H_product_rule
    exact H_product_rule.resolve_left h1
  have h_min_spec := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc kronecker_delta_index.2 h_last_component_7
  exact ht (Subtype.ext (funext fun w => by simpa [gb_result] using h_min_spec w.2))

theorem dependence_from_independence_axioms_symmetric_matrix_foundation_3 : dependence_from_independence_axioms_symmetric_matrix_foundation_2 := by
  intro h0 E _ _ d κ D a ξ φ R hD hc ha hξ ⟨kronecker_delta_index, hw0, hR⟩ bounded_integral_power_and_root
  classical
  have hdom := analytic_subalgebra_no_zero_divisors a h0 hD hc
  let coords : d → analytic_subalgebra_symmetric_matrix_foundation D a h0 := fun i =>
    ⟨fun w => a w i, fun w => a w i, ha i,
      by simpa using (h0 E d D a).2.1 (MvPolynomial.X i), fun _ => rfl⟩
  let coeff_invert_map : κ → analytic_subalgebra_symmetric_matrix_foundation D a h0 := fun k =>
    ⟨fun w => ξ w k, fun w => ξ w k, (hξ k).1, (hξ k).2, fun _ => rfl⟩
  let _ : Algebra (MvPolynomial d ℂ) (analytic_subalgebra_symmetric_matrix_foundation D a h0) :=
    (MvPolynomial.aeval coords).toRingHom.toAlgebra
  let point : D → analytic_subalgebra_symmetric_matrix_foundation D a h0 →+* ℂ := fun w =>
    (Pi.evalRingHom (fun _ : D => ℂ) w).comp (analytic_subalgebra_symmetric_matrix_foundation D a h0).val.toRingHom
  have h_point_eq : ∀ w x, point w x = x.1 w := fun _ _ => rfl
  have h_analytic_at_3 : ∀ w, (point w).comp (algebraMap (MvPolynomial d ℂ) _) =
      MvPolynomial.eval (a w) := fun w => RingHom.ext fun P => by
    simp only [RingHom.coe_comp, Function.comp_apply, h_point_eq, RingHom.algebraMap_toAlgebra,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_eval_commute_symmetric_matrix_foundation_3 _ coords P w
  have h_subspace_bound_2 : ∀ w, (point w).comp (MvPolynomial.aeval coeff_invert_map).toRingHom =
      MvPolynomial.eval (ξ w) := fun w => RingHom.ext fun P => by
    simp only [RingHom.coe_comp, Function.comp_apply, h_point_eq, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact aeval_eval_commute_symmetric_matrix_foundation_3 _ coeff_invert_map P w
  have forall_symmetric_matrix : ∀ (w : D) (p : Polynomial (MvPolynomial d ℂ)) (x : analytic_subalgebra_symmetric_matrix_foundation D a h0),
      (Polynomial.aeval x p).1 w = eval_mod_p p (a w) (x.1 w) := by
    intro w p x
    rw [← h_point_eq, Polynomial.aeval_def, Polynomial.hom_eval₂, h_analytic_at_3, eval_mod_p, Polynomial.eval_map,
      h_point_eq]
  have : Algebra.IsAlgebraic (MvPolynomial d ℂ) (analytic_subalgebra_symmetric_matrix_foundation D a h0) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨F, -, ⟨P, hP0, hP⟩, lift_upper_half_plane⟩ := x.2
    refine ⟨P, hP0, Subtype.ext (funext fun w => ?_)⟩
    rw [forall_symmetric_matrix, lift_upper_half_plane]
    exact hP w w.2
  set f := R.map (MvPolynomial.aeval coeff_invert_map).toRingHom with hf
  have h_map_eval_commute : ∀ w, f.map (point w) = R.map (MvPolynomial.eval (ξ w)) := fun w => by
    rw [hf, Polynomial.map_map, h_subspace_bound_2]
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    intro h
    apply hR
    rw [← h_map_eval_commute ⟨kronecker_delta_index, hw0⟩, h, Polynomial.map_zero]
  obtain ⟨g, hg0, q, hq⟩ := Polynomial.exists_dvd_map_of_isAlgebraic (R := MvPolynomial d ℂ) rational_in_zmultiples_implies_zero
  refine ⟨g, hg0, fun w hw => ?_⟩
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := congrArg (fun p => (p.map (point ⟨w, hw⟩)).eval (φ w)) hq
  simp only [Polynomial.map_map, h_analytic_at_3, Polynomial.map_mul, Polynomial.eval_mul, h_map_eval_commute] at map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
  rw [eval_mod_p, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
  have := bounded_integral_power_and_root w hw
  rw [eval_mod_p] at this
  rw [this, zero_mul]

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
