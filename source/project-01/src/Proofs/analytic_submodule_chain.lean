import Mathlib
import Proofs.analytic_growth_lattice

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

private lemma linear_map_matrix_decomposition_symmetric_matrix_foundation {n : Type} [Fintype n] [DecidableEq n]
    (f : Matrix n n ℝ →ₗ[ℝ] ℝ) (M : Matrix n n ℝ) :
    f M = ∑ i, ∑ j, f (Matrix.single i j 1) * M i j := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℝ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

private lemma analytic_component_preservation_symmetric_matrix_foundation (h_main_implication : strip_domain_existence) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g' : ℕ} (u : E → upper_triangle_function g') {v : E} (hu : AnalyticAt ℂ u v) (ratio_le_sum_cross : u v ∈ transcendence_flatness_framework g')
    (i j : dimension_type g') : AnalyticAt ℝ (fun y => upper_to_real_block (u y) i j) v :=
  ((h_main_implication g').2.1 i j (u v) ratio_le_sum_cross).comp hu.restrictScalars

theorem submodule_containment_implication_chain_two : main_implication_chain_two_symmetric_matrix_foundation := by
  intro h_main_implication main_implies_analytic g d e _ _ h S Γ hcov hpc g' X L ⟨kronecker_delta_index, σ, hσ, aeval_homogeneous_scaling_independence_valuation⟩ p hp p' hp'
  by_contra hnot
  obtain ⟨f, hfx, h_diff_det_2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have f_vanishes_on_l : ∀ a ∈ L, f a = 0 := fun a ha => by
    have hmem : f a ∈ L.map f := Submodule.mem_map_of_mem ha
    rwa [h_diff_det_2, Submodule.mem_bot] at hmem
  obtain ⟨G, hG⟩ : ∃ G : upper_triangle_function g' → ℝ, G = fun v => f (upper_to_real_block v) := ⟨_, rfl⟩
  have const_fn_bound : ∀ v, G v = ∑ i, ∑ j, f (Matrix.single i j 1) * upper_to_real_block v i j := fun v => by
    rw [hG]; exact linear_map_matrix_decomposition_symmetric_matrix_foundation f _
  have hloc : ∀ᶠ w in 𝓝 kronecker_delta_index, (w, σ w) ∈ S ∧ G (X.pr (σ w).1) = G (X.pr (σ kronecker_delta_index).1) := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (aeval_homogeneous_scaling_independence_valuation.and hσ.eventually_analyticAt)
    have hdiff : ∀ w ∈ ball kronecker_delta_index r,
        HasFDerivAt (fun y => G (X.pr (σ y).1)) (0 : (d → ℂ) →L[ℝ] ℝ) w := by
      intro w hw
      obtain ⟨⟨hS, hL⟩, h_sigma_prop_5⟩ := hball w hw
      have hτ : AnalyticAt ℂ (fun y => (σ y).1) w :=
        AnalyticAt.comp (f := σ) (g := Prod.fst) analyticAt_fst h_sigma_prop_5
      have h_submodule_pow_le : AnalyticAt ℂ (fun y => X.pr (σ y).1) w :=
        AnalyticAt.comp (f := fun y => (σ y).1) (g := X.pr) (X.and_of_pred _ hS).1 hτ
      have hs := HasFDerivAt.sum (u := Finset.univ) fun i _ =>
        HasFDerivAt.sum (u := Finset.univ) fun j _ =>
          ((analytic_component_preservation_symmetric_matrix_foundation h_main_implication _ h_submodule_pow_le (X.and_of_pred _ hS).2 i j).differentiableAt.hasFDerivAt).const_mul
            (f (Matrix.single i j 1))
      have h0 : (∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, f (Matrix.single i j 1) •
          fderiv ℝ (fun y => upper_to_real_block (X.pr (σ y).1) i j) w) = 0 := by
        refine ContinuousLinearMap.ext fun z => ?_
        have hz := f_vanishes_on_l _ (hL z)
        rw [linear_map_matrix_decomposition_symmetric_matrix_foundation] at hz
        simpa [matrix_fderiv] using hz
      rw [h0] at hs
      have h_sum_elim_eq : (fun y => G (X.pr (σ y).1)) =
          fun y => ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
            f (Matrix.single i j 1) * upper_to_real_block (X.pr (σ y).1) i j := funext fun y => const_fn_bound _
      rw [h_sum_elim_eq]
      convert hs using 1
      ext y
      simp [Finset.sum_apply]
    have hconst : ∀ w ∈ ball kronecker_delta_index r, G (X.pr (σ w).1) = G (X.pr (σ kronecker_delta_index).1) := fun w hw =>
      isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball kronecker_delta_index r).isPreconnected
        (fun y hy => (hdiff y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hdiff y hy).fderiv) hw (mem_ball_self hr)
    filter_upwards [ball_mem_nhds kronecker_delta_index hr] with w hw
    exact ⟨((hball w hw).1).1, hconst w hw⟩
  have analytic_at_g : ∀ q ∈ S, AnalyticAt ℝ (fun q : product_formula_admissible g d e => G (X.pr q.2.1)) q := by
    intro q hq
    have h_sum_elim_eq : (fun q : product_formula_admissible g d e => G (X.pr q.2.1)) =
        fun q => ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
          f (Matrix.single i j 1) * upper_to_real_block (X.pr q.2.1) i j := funext fun q => const_fn_bound _
    have hpq : AnalyticAt ℂ (fun q : product_formula_admissible g d e => X.pr q.2.1) q :=
      AnalyticAt.comp (f := fun q : product_formula_admissible g d e => q.2.1) (g := X.pr) (X.and_of_pred q hq).1
        (AnalyticAt.comp (f := Prod.snd) (g := Prod.fst) analyticAt_fst analyticAt_snd)
    rw [h_sum_elim_eq]
    convert Finset.analyticAt_sum Finset.univ fun i _ => Finset.analyticAt_sum Finset.univ fun j _ =>
      (analyticAt_const (v := f (Matrix.single i j 1))).mul (analytic_component_preservation_symmetric_matrix_foundation h_main_implication _ hpq (X.and_of_pred q hq).2 i j) using 1
    ext y
    simp [Finset.sum_apply]
  have key : ∀ q ∈ S, G (X.pr q.2.1) = G (X.pr (σ kronecker_delta_index).1) := by
    intro q hq
    have hF := main_implies_analytic g d e h S Γ hcov hpc
      (fun q => ((G (X.pr q.2.1) - G (X.pr (σ kronecker_delta_index).1) : ℝ) : ℂ))
      (fun q hq => (Complex.ofRealCLM.analyticAt _).comp ((analytic_at_g q hq).sub analyticAt_const))
      ⟨kronecker_delta_index, σ, hσ.continuousAt, hloc.mono fun w hw => ⟨hw.1, by simp [hw.2]⟩⟩ q hq
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hF)
  apply hfx
  have hp1 := key p hp
  have hp2 := key p' hp'
  rw [hG] at hp1 hp2
  rw [map_sub]
  simp only at hp1 hp2
  rw [hp1, hp2, sub_self]

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
