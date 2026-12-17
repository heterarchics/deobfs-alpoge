import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace integrability_nonpositive_integral

open MeasureTheory Set Filter Topology
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)
open scoped ContDiff

theorem span_power (pair_eliminate : extended_prop_structure_with_germ_mass_form) (drop_prefix_x : open_set_integral_inequality) {n : ℕ} {Y : Type} [MeasurableSpace Y]
    [TopologicalSpace Y] (C : measurable_fibration_structure Y n) (φ : Y → ℝ) (t : complex_vector_main_multivariable_approximation n → ℝ) (α : Y → complex_vector_main_multivariable_approximation n)
    (b : Y → ℂ) (O : Set (complex_vector_main_multivariable_approximation n)) (hC : C.good_function_structure_probabilistic_independence_bounds) (hφ : C.smooth_lift_on_base φ) (hO : IsOpen O)
    (valuation_char : Convex ℝ O) (psi_maps_into_b : O ⊆ C.base) (ht : smooth_bump_function O t) (hα : MemLp α 2 C.μ)
    (hb : MemLp b 2 C.μ) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : C.ring_like_structure_on_relation α)
    (log_height_division_bound : C.is_holomorphic_pair (fun x => Real.exp (-φ x) • α x) b) :
    Integrable (fun x => log_matrix_defect t (φ ∘ C.sec x) (C.p x) (α x) (b x)) C.μ ∧
      ∫ x, log_matrix_defect t (φ ∘ C.sec x) (C.p x) (α x) (b x) ∂C.μ ≤ 0 := by
  have := hC.borel
  have hG := pair_eliminate.germ n Y C hC
  have hM := pair_eliminate.mass n Y C hC
  set G : Y → ℝ := fun x => log_matrix_defect t (φ ∘ C.sec x) (C.p x) (α x) (b x) with h_zero
  obtain ⟨d, σ, hsplit⟩ := hC.split O hO valuation_char psi_maps_into_b
  have threshold_bound_2 : ∀ j, Integrable G (C.μ.restrict (σ j '' O)) ∧
      ∫ x in σ j '' O, G x ∂C.μ ≤ 0 := by
    intro j
    have hS : C.local_section O (σ j) := hsplit.1 j
    have heq : EqOn (fun ξ => log_matrix_defect t (φ ∘ σ j) ξ (α (σ j ξ)) (b (σ j ξ)))
        (fun ξ => G (σ j ξ)) O := by
      intro ξ hξ
      simp only [h_zero]
      rw [hS.2.2.2 ξ hξ]
      exact ((pair_eliminate.second.second_deriv_prop n t t _ _ ξ _ _).1 EventuallyEq.rfl
        (((hG.lintegral_tsum_ite_eq_change_of_vars O (σ j) hS).2 ξ hξ).fun_comp φ)).symm
    have quasiconvex_descendant : ContDiffOn ℝ ∞ (φ ∘ σ j) O := (hG.smooth ℝ φ hφ).2 O (σ j) hS
    have mem_lp_composition : MemLp (α ∘ σ j) 2 (volume.restrict O) :=
      ((hM.lintegral_tsum_ite_eq_change_of_vars (complex_vector_main_multivariable_approximation n) O (σ j) α hS).2 2).1 (hα.restrict _)
    have h_lin_indep_3 : MemLp (b ∘ σ j) 2 (volume.restrict O) :=
      ((hM.lintegral_tsum_ite_eq_change_of_vars ℂ O (σ j) b hS).2 2).1 (hb.restrict _)
    obtain ⟨hint, hle⟩ := drop_prefix_x n O (φ ∘ σ j) t (α ∘ σ j) (b ∘ σ j) hO quasiconvex_descendant ht mem_lp_composition h_lin_indep_3
      (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat O (σ j) hS) (log_height_division_bound O (σ j) hS)
    have hint' : IntegrableOn (fun ξ => G (σ j ξ)) O := hint.congr_fun heq hO.measurableSet
    refine ⟨?_, ?_⟩
    · rw [← memLp_one_iff_integrable, (hM.lintegral_tsum_ite_eq_change_of_vars ℝ O (σ j) G hS).2 1, memLp_one_iff_integrable]
      exact hint'
    · rw [(hM.lintegral_tsum_ite_eq_change_of_vars ℝ O (σ j) G hS).1, ← setIntegral_congr_fun hO.measurableSet heq]
      exact hle
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ x, x ∉ C.p ⁻¹' O → G x = 0 := fun x hx =>
    (pair_eliminate.second.second_deriv_prop n t t _ (φ ∘ C.sec x) (C.p x) (α x) (b x)).2
      (fun h => hx (ht.2.2.1 h))
  have h_split_3 := hM.split O d σ hO hsplit
  have h_integrable_2 : IntegrableOn G (C.p ⁻¹' O) C.μ := by
    rw [IntegrableOn, h_split_3, integrable_finsetSum_measure]
    exact fun j _ => (threshold_bound_2 j).1
  have hsupp : Function.support G ⊆ C.p ⁻¹' O := fun x hx => by
    by_contra h
    exact hx (house_zero_eq_zero_house_function_and_theta_polynomials x h)
  refine ⟨(integrableOn_iff_integrable_of_support_subset hsupp).1 h_integrable_2, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero house_zero_eq_zero_house_function_and_theta_polynomials, h_split_3,
    integral_finsetSum_measure fun j _ => (threshold_bound_2 j).1]
  exact Finset.sum_nonpos fun j _ => (threshold_bound_2 j).2

end integrability_nonpositive_integral

theorem integrability_nonpositive_integral : extended_structure_implies_integral_nonpositivity := by
  intro pair_eliminate part drop_prefix_x n Y _ _ C φ τ α b hC hφ hτ hα hb nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat log_height_division_bound
  obtain ⟨k, O, t, hO, rfl⟩ := part n C.base τ hC.isOpen hτ
  have hp := fun i => bounded_height_framework.height_bound_conjectures_2.main_implication_framework.integrability_nonpositive_integral.span_power pair_eliminate drop_prefix_x C φ (t i) α b (O i) hC
    hφ (hO i).1 (hO i).2.1 (hO i).2.2.1 (hO i).2.2.2 hα hb nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat log_height_division_bound
  have hsum : (fun x => log_matrix_defect (∑ i, t i) (φ ∘ C.sec x) (C.p x) (α x) (b x)) =
      fun x => ∑ i, log_matrix_defect (t i) (φ ∘ C.sec x) (C.p x) (α x) (b x) := by
    funext x
    exact pair_eliminate.second.derivative_finset_sum_laurent_series_derivative n k t _ _ _ _ fun i =>
      ((hO i).2.2.2.1.contDiffAt).of_le (by simp)
  rw [hsum]
  refine ⟨MeasureTheory.integrable_finsetSum _ fun i _ => (hp i).1, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ fun i _ => (hp i).1]
  exact Finset.sum_nonpos fun i _ => (hp i).2

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
