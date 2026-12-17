import Proofs.iterated_derivative_taylor
import Proofs.subfield_polynomial_liftable

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z
open MvPolynomial Filter Topology
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal)
variable {κ κ' : Type} {η y : κ → ℂ} {s : ℕ}

lemma zariski_closure_membership_iff : y ∈ local_index_type η ↔ ∀ Q : MvPolynomial κ algebraic_closure_Q_in_C, aeval η Q = 0 → aeval y Q = 0 := by
  rw [local_index_type, coefficient_vanishing_ideal, zeroLocus_span]
  refine ⟨fun h Q e => ?_, fun h P ⟨a, e⟩ => ?_⟩
  · rw [← aeval_map_algebraMap ℂ] at e ⊢
    exact h _ ⟨theta_series_lie_algebra.galois_finite_fiber_bound.over_subfield_iff_liftable.2 ⟨Q, rfl⟩, e⟩
  · obtain ⟨Q, rfl⟩ := theta_series_lie_algebra.galois_finite_fiber_bound.over_subfield_iff_liftable.1 a
    rw [aeval_map_algebraMap]
    exact h Q ((aeval_map_algebraMap ℂ η Q).symm.trans e)
lemma eta_in_zariski_closure : η ∈ local_index_type η := zariski_closure_membership_iff.2 fun _ => id
lemma zariski_closure_composition (π : κ' → κ) (h : y ∈ local_index_type η) : y ∘ π ∈ local_index_type (η ∘ π) := zariski_closure_membership_iff.2 fun Q e => by
  rw [← aeval_rename] at e ⊢
  exact zariski_closure_membership_iff.1 h _ e
lemma zariski_closure_rational_polynomial_vanishing (h : y ∈ local_index_type η) (Q : MvPolynomial κ ℚ) (e : aeval η Q = 0) : aeval y Q = 0 := by
  rw [← aeval_map_algebraMap algebraic_closure_Q_in_C] at e ⊢
  exact zariski_closure_membership_iff.1 h _ e
lemma nonvanishing_excludes_ideal_membership {P : MvPolynomial κ ℂ} (h : y ∈ local_index_type η) (e : eval y P ≠ 0) : P ∉ coefficient_vanishing_ideal algebraic_closure_Q_in_C η := fun m => e (h P m)
variable [Fintype κ] [Fintype κ'] {I : Fin s → κ} {β β' : algebraic_element s → κ → ℂ} {w : algebraic_element s}
lemma poly_degree_bound_structure.ev (h : poly_degree_bound_structure η I β w) : ∀ᶠ w' in 𝓝 w, poly_degree_bound_structure η I β w' := h.1.eventually_analyticAt.and h.2.eventually_nhds
lemma poly_degree_bound_structure.is_lift_unique (h : poly_degree_bound_structure η I β w) (u : ∀ᶠ y' in 𝓝 (β w), y' ∈ local_index_type η → y' = β' (y' ∘ I)) : β =ᶠ[𝓝 w] β' := by
  filter_upwards [h.2, h.1.continuousAt.eventually u] with z a b
  rw [b a.1, a.2]
lemma poly_degree_bound_structure.comp (π : κ' → κ) {I' : Fin s → κ'} (h : poly_degree_bound_structure η (π ∘ I') β w) : poly_degree_bound_structure (η ∘ π) I' (fun z => β z ∘ π) w :=
  ⟨analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.1 h.1 (π j), h.2.mono fun _ a => ⟨zariski_closure_composition π a.1, a.2⟩⟩
lemma poly_degree_bound_structure.congr (h : poly_degree_bound_structure η I β w) (e : β =ᶠ[𝓝 w] β') : poly_degree_bound_structure η I β' w :=
  ⟨h.1.congr e, (h.2.and e).mono fun _ a => a.2 ▸ a.1⟩
variable {A : algebraic_element s → Fin s → algebraic_element s} {f f' : algebraic_element s → ℂ}
lemma iterated_fderiv_eventually_eq (e : f =ᶠ[𝓝 w] f') : ∀ l, downward_map A l f =ᶠ[𝓝 w] downward_map A l f'
  | [] => e
  | a :: l => (iterated_fderiv_eventually_eq e l).fderiv.mono fun p h => congrArg (fun T : algebraic_element s →L[ℂ] ℂ => T (A p a)) h
lemma iterated_derivative_norm_bound.congr {i : ℕ} {x : ℝ} (h : iterated_derivative_norm_bound A i f w x) (e : f =ᶠ[𝓝 w] f') : iterated_derivative_norm_bound A i f' w x := fun l hl =>
  (iterated_fderiv_eventually_eq e l).self_of_nhds ▸ h l hl
lemma sum_family_eventually_eq {i : ℕ} {g g' : matrix_entries_in_subring_factorization_bound_matrix_iterates s i → algebraic_element s → ℂ} (e : ∀ μ, g μ =ᶠ[𝓝 w] g' μ) : taylor_determinant A g w = taylor_determinant A g' w :=
  congrArg Matrix.det (Matrix.ext fun _ μ => (iterated_fderiv_eventually_eq (e μ) _).self_of_nhds)
lemma iterated_analytic_at (a : AnalyticAt ℂ A w) (h : AnalyticAt ℂ f w) : ∀ l, AnalyticAt ℂ (downward_map A l f) w
  | [] => h
  | b :: l => ((ContinuousLinearMap.id ℂ (algebraic_element s →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ (iterated_analytic_at a h l).fderiv
      (analyticAt_pi_iff.1 a b)
lemma sum_family_analytic_at {i : ℕ} {g : matrix_entries_in_subring_factorization_bound_matrix_iterates s i → algebraic_element s → ℂ} (a : AnalyticAt ℂ A w) (h : ∀ μ, AnalyticAt ℂ (g μ) w) : AnalyticAt ℂ (taylor_determinant A g) w := by
  unfold taylor_determinant
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun _ _ => iterated_analytic_at a (h _) _)

end almost_complex_lattice_automorphic.Z
