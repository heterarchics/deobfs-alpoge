import Mathlib
import Proofs.analytic_ode_continuation

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

private lemma analytic_comp_linear_map_symmetric_matrix_foundation {g : ℕ} (left_kernel_of_one_minus_eps : matrix_analytic_on ℝ (upper_to_real_block (g := g)) (transcendence_flatness_framework g)) (α : ℂ → upper_triangle_function g)
    (u : ℂ) (hα : AnalyticAt ℂ α u) (hu : α u ∈ transcendence_flatness_framework g) (φ : matrix_over g ℝ →ₗ[ℝ] ℝ) :
    AnalyticAt ℝ (fun z => φ (upper_to_real_block (α z))) u := by
  classical
  have hα' : AnalyticAt ℝ α u := hα.restrictScalars (𝕜 := ℝ)
  have h_p_divides : ∀ i j, AnalyticAt ℝ (fun z => upper_to_real_block (α z) i j) u := fun i j =>
    (left_kernel_of_one_minus_eps i j (α u) hu).comp hα'
  have exp_nilpotent_intertiner : (fun z => φ (upper_to_real_block (α z))) =
      fun z => ∑ i, ∑ j, upper_to_real_block (α z) i j * φ (Matrix.single i j 1) := by
    funext z
    conv_lhs => rw [Matrix.matrix_eq_sum_single (upper_to_real_block (α z))]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [exp_nilpotent_intertiner]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  exact (h_p_divides i j).mul analyticAt_const

theorem main_composition_theorem_placeholder : main_composition_theorem_chain := by
  intro delta_x_expansion_sum h_main_implication h_const_prime_dim g α Δ L hΔ hα hmaps double_submodule_via_product hu2 hN hL homogeneous_form_eval_diophantine_approximation_main_2
  have left_kernel_of_one_minus_eps : matrix_analytic_on ℝ (upper_to_real_block (g := g)) (transcendence_flatness_framework g) := (h_main_implication g).2.1
  have hdiff : ∀ u ∈ Δ, upper_to_real_block (α u) - upper_to_real_block (α double_submodule_via_product) ∈ L := by
    intro u hu
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L _).1 fun φ hφ => ?_
    have h_phi_eq_i : ∀ x ∈ L, φ x = 0 := fun x hx => (Submodule.mem_dualAnnihilator φ).1 hφ x hx
    have han : AnalyticOnNhd ℝ (fun z => φ (upper_to_real_block (α z)) - φ (upper_to_real_block (α double_submodule_via_product))) Δ := fun z hz =>
      (analytic_comp_linear_map_symmetric_matrix_foundation left_kernel_of_one_minus_eps α z (hα z hz) (hmaps hz) φ).sub analyticAt_const
    have house_zero_eq_zero_house_function_and_theta_polynomials : (fun z => φ (upper_to_real_block (α z)) - φ (upper_to_real_block (α double_submodule_via_product))) =ᶠ[𝓝 double_submodule_via_product] 0 := by
      filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with z hz
      simp [← map_sub, h_phi_eq_i _ hz]
    have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΔ hu2 house_zero_eq_zero_house_function_and_theta_polynomials hu
    simpa [← map_sub] using this
  have hnorm : ∀ u ∈ Δ, sub_equiv_mapped_inductive (upper_to_real_block (α u)) L := by
    intro u hu a ha
    have hd := hdiff u hu
    have key : upper_to_real_block (α u) * a - a * upper_to_real_block (α u) =
        (upper_to_real_block (α double_submodule_via_product) * a - a * upper_to_real_block (α double_submodule_via_product)) +
          ((upper_to_real_block (α u) - upper_to_real_block (α double_submodule_via_product)) * a - a * (upper_to_real_block (α u) - upper_to_real_block (α double_submodule_via_product))) := by
      noncomm_ring
    rw [key]
    exact L.add_mem (hN a ha) (hL _ hd a ha)
  have hsq : ∀ u ∈ Δ, upper_to_real_block (α u) * upper_to_real_block (α u) = -1 := fun u hu =>
    ((delta_x_expansion_sum g (sym (α u)) (hmaps hu)).2.1).1
  have hcont : ContinuousOn (fun u => upper_to_real_block (α u)) Δ := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    intro u hu
    exact (left_kernel_of_one_minus_eps i j (α u) (hmaps hu)).continuousAt.comp
      ((hα u hu).restrictScalars (𝕜 := ℝ)).continuousAt |>.continuousWithinAt
  intro u hu
  exact ⟨hnorm u hu, hdiff u hu,
    h_const_prime_dim g ℂ Δ (fun u => upper_to_real_block (α u)) L hΔ hcont (fun x hx => ⟨hsq x hx, hnorm x hx⟩) u hu double_submodule_via_product hu2⟩

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
