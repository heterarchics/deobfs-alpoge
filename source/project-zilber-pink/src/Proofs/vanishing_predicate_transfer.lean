import Proofs.analytic_dependence_pigeonhole
import Proofs.analytic_interpolation_path
import Proofs.symmetric_matrix_foundation_2

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.C
open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses matrix_quadratic_form_bounds.noetherian_fiberwise_analysis matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.vanishing_ideal_cone_geometry Matrix MvPolynomial Filter Topology
variable {g : ℕ}

theorem vanishing_implies_Q_holds {N J : Type} {φ : N → upper_triangle_function g → ℂ} {cf : J → doubled_fin_pair g → upper_triangle_function g → ℂ} {Q : (doubled_fin_pair g → ℂ) → triplet_structure g → Prop}
    (hQ : ∀ d z, (∀ n, φ n z = 0) ∧ (∀ l, ∑ a, d a * cf l a z = 0) → Q d (sym z)) {v : doubled_fin_pair g → ℤ} {p : upper_triangle_function g}
    (hp : transcendence_flatness_framework g ∈ 𝓝 p) (h : isomorphism_data_affine_map_intertwining φ cf (fun a => v a) p) : uniformizer_structure Q v (sym p) := by
  obtain ⟨d, ζ, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := h
  choose H h_alg_indep_apply hH using h7
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h2.eventually_analyticAt.and
    (h1.eventually_analyticAt.and (reduction_coordinate_height_dichotomy.and ((eventually_all.2 fun e => eventually_all.2 fun e' => hH e e').and
      (h2.continuousAt.eventually_mem (h3.symm ▸ hp))))))
  have hm : ∀ t ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * t ∈ Metric.ball (0 : ℂ) r := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr ht
  have hl : ∀ t : ℂ, DifferentiableAt ℂ (fun t : ℂ => (r : ℂ) * t) t := fun t => by fun_prop
  refine ⟨fun t => sym (ζ (r * t)), fun t => d (r * t), fun a b t ht => ?_, fun e t ht => ?_,
    by simp [h3], by simp [h4], ?_, fun e e' => ⟨H e e', h_alg_indep_apply e e', fun t ht =>
      (hb _ (hm t ht)).2.2.2.1 e e'⟩, fun t ht => ⟨(hb _ (hm t ht)).2.2.2.2.1, (hb _ (hm t ht)).2.2.2.2.2,
      hQ _ _ (hb _ (hm t ht)).2.2.1⟩⟩
  · exact ((sym_entry_analytic (hb _ (hm t ht)).1 a b).differentiableAt.comp t (hl t)).differentiableWithinAt
  · exact ((analyticAt_pi_iff.1 (hb _ (hm t ht)).2.1 e).differentiableAt.comp t (hl t)).differentiableWithinAt
  · by_contra hcon
    apply h5
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with s hs
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    by_contra kernel_nonzero
    refine hcon ⟨s / r, ?_, fun e => kernel_nonzero ?_⟩
    · rw [mem_ball_zero_iff] at hs ⊢
      rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
    · have := sym_injective_analytic_parametrization e
      rwa [mul_zero, h3, mul_div_cancel₀ _ hr0] at this

end approximation_growth_bounds.C
