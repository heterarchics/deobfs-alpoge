import Mathlib
import Proofs.analytic_ode_continuation
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

private lemma dual_matrix_expand_single_entry {n : Type} [Fintype n] [DecidableEq n]
    (f : Module.Dual ℂ (Matrix n n ℂ)) (M : Matrix n n ℂ) :
    f M = ∑ p, ∑ q, f (Matrix.single p q 1) * M p q := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [show Matrix.single p q (M p q) = M p q • Matrix.single p q (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

private lemma submodule_dual_annihilator {n : Type} [Fintype n] (S : Submodule ℂ (Matrix n n ℂ))
    (M : Matrix n n ℂ) (h : ∀ f : Module.Dual ℂ (Matrix n n ℂ), (∀ x ∈ S, f x = 0) → f M = 0) :
    M ∈ S := by
  by_contra hM
  obtain ⟨f, hf, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hM inferInstance
  refine hf (h f fun x hx => ?_)
  have hx' : f x ∈ S.map f := Submodule.mem_map_of_mem hx
  rwa [hS, Submodule.mem_bot] at hx'

private lemma dual_of_analytic_matrix_analytic {d n : Type} [Fintype d] [Fintype n] [DecidableEq n]
    (F : (d → ℂ) → Matrix n n ℂ) (s : Set (d → ℂ)) (hF : matrix_analytic_on ℂ F s)
    (f : Module.Dual ℂ (Matrix n n ℂ)) : AnalyticOnNhd ℂ (fun w => f (F w)) s := by
  have e : (fun w => f (F w)) = fun w => ∑ p, ∑ q, f (Matrix.single p q 1) * F w p q :=
    funext fun w => dual_matrix_expand_single_entry f (F w)
  rw [e]
  exact Finset.analyticOnNhd_fun_sum _ fun p _ => Finset.analyticOnNhd_fun_sum _ fun q _ =>
    analyticOnNhd_const.mul (hF p q)

private lemma dual_of_holomorphic_matrix_holomorphic {d n : Type} [Fintype n] [DecidableEq n] (h0 : triangular_action_conditions)
    (D : Set (d → ℂ)) (F : (d → ℂ) → Matrix n n ℂ) (hF : ∀ p q, algebraic_dependence_identity D fun w => F w p q)
    (f : Module.Dual ℂ (Matrix n n ℂ)) : algebraic_dependence_identity D fun w => f (F w) := by
  have h := (h0 (d → ℂ) d D id).1 (n × n) (fun w k => F w k.1 k.2)
    (∑ p, ∑ q, MvPolynomial.C (f (Matrix.single p q 1)) * MvPolynomial.X (p, q))
    (fun k => hF k.1 k.2)
  have e : (fun w => f (F w)) = fun w => MvPolynomial.eval (fun k : n × n => F w k.1 k.2)
      (∑ p, ∑ q, MvPolynomial.C (f (Matrix.single p q 1)) * MvPolynomial.X (p, q)) := by
    funext w
    rw [dual_matrix_expand_single_entry f (F w)]
    simp [map_sum]
  unfold algebraic_dependence_identity
  rw [e]
  exact h

private lemma submodule_membership_near_analytic {d n : Type} [Fintype d] [Fintype n] [DecidableEq n]
    (S : Submodule ℂ (Matrix n n ℂ)) (F : (d → ℂ) → Matrix n n ℂ) (w v : d → ℂ)
    (hF : matrix_analytic_on ℂ F {w}) (hS : ∀ᶠ y in 𝓝 w, F y ∈ S) : matrix_fderiv ℂ F w v ∈ S := by
  refine submodule_dual_annihilator S _ fun f hf => ?_
  have hd : ∀ p q, HasFDerivAt (fun y => F y p q) (fderiv ℂ (fun y => F y p q) w) w :=
    fun p q => ((hF p q) w rfl).differentiableAt.hasFDerivAt
  have hsum : HasFDerivAt (fun y => f (F y))
      (∑ p, ∑ q, f (Matrix.single p q 1) • fderiv ℂ (fun y => F y p q) w) w := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun q _ => (hd p q).const_mul (f (Matrix.single p q 1))
    convert h using 1
    funext y
    exact dual_matrix_expand_single_entry f (F y)
  have house_zero_eq_zero_house_function_and_theta_polynomials : HasFDerivAt (fun y => f (F y)) (0 : (d → ℂ) →L[ℂ] ℂ) w :=
    (hasFDerivAt_const 0 w).congr_of_eventuallyEq (hS.mono fun y hy => hf _ hy)
  have h2 := congrArg (fun L : (d → ℂ) →L[ℂ] ℂ => L v) (hsum.unique house_zero_eq_zero_house_function_and_theta_polynomials)
  rw [dual_matrix_expand_single_entry]
  simpa [matrix_fderiv] using h2

private lemma span_closed_under_commutator {n : Type} [Fintype n] (s : Set (Matrix n n ℂ))
    (h : ∀ x ∈ s, ∀ y ∈ s, x * y - y * x ∈ Submodule.span ℂ s) : submodule_is_closed_under_commutator (Submodule.span ℂ s) := by
  have h1 : ∀ x ∈ s, ∀ y ∈ Submodule.span ℂ s, x * y - y * x ∈ Submodule.span ℂ s := by
    intro x hx y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add y z _ _ hy hz =>
      convert add_mem hy hz using 1
      noncomm_ring
    | smul r y _ hy =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ r hy
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx => exact h1 x hx y hy
  | zero => simp
  | add x z _ _ hx hz =>
    convert add_mem hx hz using 1
    noncomm_ring
  | smul r x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ r hx

theorem matrix_det_nonvanishing_convexity_properties : matrix_det_nonvanishing_convex_prop := by
  intro h0 h1 hA hB hC d n _ _ _ _ c a Δ D h_min_bound_2 hc differentiability_of_matrix_determinant house_one_le_one_house_function_and_theta_polynomials h_hypothesis_2
  obtain ⟨hom, h_one_le_mul, hchain⟩ := hA d n c D h_min_bound_2.h_domain_open hc differentiability_of_matrix_determinant
  have has_deriv_at_smul_single : ∀ u ∈ Δ, ∑ i, deriv (fun t => a t i) u • alternating_bilinear_form_siegel_parabolic_covering c i (a u) = 0 := by
    intro u hu
    have e := hchain a u (h_min_bound_2.analytic u hu) (h_min_bound_2.maps hu)
    rw [house_one_le_one_house_function_and_theta_polynomials u hu, mul_one] at e
    rw [← e]
    ext p q
    have hc1 : (fun t => c (a t) p q) =ᶠ[𝓝 u] fun _ => (1 : Matrix n n ℂ) p q :=
      Filter.eventually_of_mem (h_min_bound_2.isOpen.mem_nhds hu) fun t ht => congrFun (congrFun (house_one_le_one_house_function_and_theta_polynomials t ht) p) q
    simp only [matrix_fderiv, Matrix.of_apply, Matrix.zero_apply]
    rw [hc1.fderiv_eq]
    simp
  obtain ⟨double_submodule_via_product, hu2, K, μ, hμ, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hB d n (alternating_bilinear_form_siegel_parabolic_covering c) a Δ D h_min_bound_2 hom h_hypothesis_2
  have exists_lift_with_decomposition : a double_submodule_via_product ∈ D := h_min_bound_2.maps hu2
  have hΔ : ∀ᶠ u in 𝓝 double_submodule_via_product, u ∈ Δ := h_min_bound_2.isOpen.mem_nhds hu2
  have box_extension_bound : ∀ᶠ u in 𝓝 double_submodule_via_product, ∀ j, alternating_bilinear_form_siegel_parabolic_covering c j (a u) ∈
      Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c i (a double_submodule_via_product)) := by
    refine hC d n (alternating_bilinear_form_siegel_parabolic_covering c) a double_submodule_via_product K μ (h_min_bound_2.analytic double_submodule_via_product hu2)
      (fun i p q => (hom i p q).mono (Set.singleton_subset_iff.2 exists_lift_with_decomposition)) hμ homogeneous_form_eval_diophantine_approximation_main_2 ?_
    filter_upwards [hΔ] with u hu
    refine ⟨has_deriv_at_smul_single u hu, fun j => ?_⟩
    have unitary_inverse_product := h_one_le_mul (a u) (h_min_bound_2.maps hu)
    calc ∑ i, deriv (fun t => a t i) u •
          (matrix_fderiv ℂ (alternating_bilinear_form_siegel_parabolic_covering c j) (a u) (Pi.single i 1) - matrix_fderiv ℂ (alternating_bilinear_form_siegel_parabolic_covering c i) (a u) (Pi.single j 1))
        = ∑ i, deriv (fun t => a t i) u •
          (alternating_bilinear_form_siegel_parabolic_covering c i (a u) * alternating_bilinear_form_siegel_parabolic_covering c j (a u) - alternating_bilinear_form_siegel_parabolic_covering c j (a u) * alternating_bilinear_form_siegel_parabolic_covering c i (a u)) :=
          Finset.sum_congr rfl fun i _ => by rw [unitary_inverse_product i j]
      _ = (∑ i, deriv (fun t => a t i) u • alternating_bilinear_form_siegel_parabolic_covering c i (a u)) * alternating_bilinear_form_siegel_parabolic_covering c j (a u) -
          alternating_bilinear_form_siegel_parabolic_covering c j (a u) * ∑ i, deriv (fun t => a t i) u • alternating_bilinear_form_siegel_parabolic_covering c i (a u) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_sub, smul_mul_assoc, mul_smul_comm]
      _ = 0 := by rw [has_deriv_at_smul_single u hu, zero_mul, mul_zero, sub_zero]
  have cubic_diophantine_bound_for_helper_fn : ∀ w ∈ D, ∀ j, alternating_bilinear_form_siegel_parabolic_covering c j w ∈ Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c i (a double_submodule_via_product)) := by
    intro w hw j
    refine submodule_dual_annihilator _ _ fun f hf => ?_
    refine (h1 d).1 D (fun w => f (alternating_bilinear_form_siegel_parabolic_covering c j w)) a double_submodule_via_product h_min_bound_2.h_domain_open h_min_bound_2.conv.isPreconnected
      (dual_of_analytic_matrix_analytic (alternating_bilinear_form_siegel_parabolic_covering c j) D (hom j) f) (dual_of_holomorphic_matrix_holomorphic h0 D (alternating_bilinear_form_siegel_parabolic_covering c j) (h_hypothesis_2 j) f)
      (h_min_bound_2.ind double_submodule_via_product hu2) ?_ w hw
    filter_upwards [box_extension_bound, hΔ] with u hn hu
    exact ⟨h_min_bound_2.maps hu, hf _ (hn j)⟩
  have homogeneous_poly_deriv_at_zero : ∀ i j, matrix_fderiv ℂ (alternating_bilinear_form_siegel_parabolic_covering c j) (a double_submodule_via_product) (Pi.single i 1) ∈
      Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c i (a double_submodule_via_product)) := fun i j =>
    submodule_membership_near_analytic _ _ _ _ (fun p q => (hom j p q).mono (Set.singleton_subset_iff.2 exists_lift_with_decomposition))
      (Filter.eventually_of_mem (h_min_bound_2.h_domain_open.mem_nhds exists_lift_with_decomposition) fun y hy => cubic_diophantine_bound_for_helper_fn y hy j)
  refine ⟨double_submodule_via_product, hu2, has_deriv_at_smul_single double_submodule_via_product hu2, span_closed_under_commutator _ ?_, cubic_diophantine_bound_for_helper_fn⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [← h_one_le_mul _ exists_lift_with_decomposition i j]
  exact sub_mem (homogeneous_poly_deriv_at_zero i j) (homogeneous_poly_deriv_at_zero j i)

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
