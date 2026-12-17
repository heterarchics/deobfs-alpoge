import Proofs.shift_compat_discriminant

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {g k d : ℕ}

theorem analytic_separable_deformation (pf : uniform_discriminant_family) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    {C : ℂ → step_function_structure_matrix_step_filtration_foundations ℂ g} {r : ℝ} (hr : 0 < r) (hc : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (hC : ∀ s ∈ ball (0 : ℂ) r, (C s).cardinality_delta_norm_bounds = (C 0).cardinality_delta_norm_bounds ∧ (C s).good_hypotheses) (a : Fin k → ℂ) :
    ∃ u : ℂ → integral_data k d, AnalyticAt ℂ u 0 ∧ (∀ s ∈ ball (0 : ℂ) r, shift_compatibility_discriminant_fiber_algebra (C s) a 0 (u s)) ∧
      ∀ s₀ ∈ ball (0 : ℂ) r, (pad_with_N (u s₀).2).Separable → ∀ᶠ s in 𝓝[≠] (0 : ℂ), (pad_with_N (u s).2).Separable := by
  let S : Subalgebra ℂ (ℂ → ℂ) :=
    { carrier := {F | DifferentiableOn ℂ F (ball 0 r)}
      mul_mem' := fun h h' => DifferentiableOn.mul h h'
      add_mem' := fun h h' => DifferentiableOn.add h h'
      algebraMap_mem' := fun c => differentiableOn_const c }
  obtain ⟨u, h₁, h₂, h₃, h₄⟩ := pf.implies_exists (O := ball (0 : ℂ) r) ⟨0, mem_ball_self hr⟩ S
    (fun F hF F' h => DifferentiableOn.congr hF fun s hs => (h hs).symm) (G := (C 0).cardinality_delta_norm_bounds) (C := C)
    (a := fun _ => a) (a' := fun _ => 0) hk hg hd (fun s hs => (hC s hs).symm) hc
    (fun j => differentiableOn_const (a j)) fun _ => differentiableOn_const 0
  have han : ∀ F ∈ S, AnalyticOnNhd ℂ F (ball 0 r) := fun F hF => DifferentiableOn.analyticOnNhd hF isOpen_ball
  refine ⟨u, ?_, h₄, fun s₀ hs₀ hsep => ?_⟩
  · exact AnalyticAt.prod (f := fun s => (u s).1) (g := fun s => (u s).2)
      (analyticAt_pi_iff.2 fun i => han _ (h₁ i) 0 (mem_ball_self hr))
      (analyticAt_pi_iff.2 fun i => han _ (h₂ i) 0 (mem_ball_self hr))
  · by_contra hno
    have hfr : ∃ᶠ s in 𝓝[≠] (0 : ℂ), (pad_with_N (u s).2).discr = 0 :=
      (not_eventually.1 hno).mono fun s hs => by simpa [separable_iff_discriminant_nonzero] using hs
    exact (separable_iff_discriminant_nonzero _).1 hsep ((han _ h₃).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball 0 r).isPreconnected (mem_ball_self hr) hfr hs₀)

theorem nontrivial_separable_deformation (cl : conjecture_bundle_reduced_basis_valuation) (product_gaussian_measure : subalgebra_genus_properties) (pf : uniform_discriminant_family) (sp : conjecture_main_properties) (curry_pair : normal_form_local)
    (hg : 2 * g + 2 ≤ k) (hd : d + 1 = 2 * g + k) {C : ℂ → step_function_structure_matrix_step_filtration_foundations ℂ g} {r : ℝ} (hr : 0 < r)
    (hc : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (hC : ∀ s ∈ ball (0 : ℂ) r, (C s).cardinality_delta_norm_bounds = (C 0).cardinality_delta_norm_bounds ∧ (C s).good_hypotheses) (hb : ¬ (C 0).axiomatic_witness_structure) {s₀ : ℂ}
    (hs₀ : s₀ ∈ ball (0 : ℂ) r) {α : Fin k → ℂ} {α' : Fin (k + 1) → ℂ} {v : integral_data k d} (frame_derivative_formula : shift_compatibility_discriminant_fiber_algebra (C s₀) α α' v)
    (hsep : (pad_with_N v.2).Separable) : ∃ (a : Fin k → ℂ) (u : ℂ → integral_data k d), AnalyticAt ℂ u 0 ∧ ¬ integral_data.separation_condition_fiber_polynomial_separation u ∧
      (∀ s ∈ ball (0 : ℂ) r, shift_compatibility_discriminant_fiber_algebra (C s) a 0 (u s)) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), (pad_with_N (u s).2).Separable := by
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have h₀ := (hC 0 (mem_ball_self hr)).2
  obtain ⟨B, -, hB, -⟩ := (product_gaussian_measure.2 _ g (product_gaussian_measure.1 g _ h₀)).2.2.2
  obtain ⟨Q₂, hQ₂, hinj⟩ := sp g k (C 0) B h₀ hB hg
  obtain ⟨Q₁, hQ₁⟩ := separability_polynomial_criterion cl pf (hC s₀ hs₀).2 hk hg' hd
  have kernel_nonzero : Q₁ ≠ 0 := by
    rintro rfl
    exact (hQ₁ α α' v frame_derivative_formula).1 hsep (map_zero _)
  obtain ⟨a, ha⟩ : ∃ a, MvPolynomial.eval a (Q₁ * Q₂) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero kernel_nonzero hQ₂ (MvPolynomial.funext fun a => by rw [h a, map_zero])
  rw [map_mul, mul_ne_zero_iff] at ha
  obtain ⟨u, hu, intertwining_structured_decomposition_partition_3, hs⟩ := analytic_separable_deformation pf hk hg' hd hr hc hC a
  refine ⟨a, u, hu, fun hcusp => hb ?_, intertwining_structured_decomposition_partition_3, hs s₀ hs₀ ((hQ₁ a 0 _ (intertwining_structured_decomposition_partition_3 s₀ hs₀)).2 ha.1)⟩
  refine curry_pair g k d C a u B hk hg' hd ⟨r, hr, hc, fun s hs => ⟨(hC s hs).1, (hC s hs).2, fun φ f hφ hf => ?_⟩⟩ hB
    (fun φ hφ => hinj a φ ha.2 hφ) hcusp
  exact intertwining_structured_decomposition_partition_3 s hs φ f hφ (hf.trans (shift_zero_is_id _ _).symm)

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
