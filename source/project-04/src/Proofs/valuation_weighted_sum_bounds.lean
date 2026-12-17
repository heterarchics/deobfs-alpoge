import Proofs.fiberwise_integral_finiteness

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace main_theorem_5

theorem norm_sq_nonneg_norm_sq_properties_and_scaling {m : ℕ} (v : complex_vector_main_multivariable_approximation m) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem continuous_weighted_sum {m : ℕ} : Continuous (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation m → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  fun_prop

theorem weighted_sum_monotone_last {n : ℕ} (w : complex_vector_main_multivariable_approximation (n + 1)) :
    squared_norm_sum_main_multivariable_approximation (fun _ : Fin 1 => w (Fin.last n)) ≤ squared_norm_sum_main_multivariable_approximation w := by
  unfold squared_norm_sum_main_multivariable_approximation
  rw [Fin.sum_univ_one]
  exact Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ _)

theorem projection_bound {X : Type} {n : ℕ} (V : structure_with_polynomial_data X (n + 1))
    (L : complex_vector_main_multivariable_approximation (n + 1) × complex_vector_main_multivariable_approximation (n + 1)) (x : X) : (V.line_chart L).α x ≤ V.α x := by
  show Real.log (1 + squared_norm_sum_main_multivariable_approximation (fun _ : Fin 1 => V.p x (Fin.last n))) ≤ Real.log (1 + squared_norm_sum_main_multivariable_approximation (V.p x))
  have h0 := norm_sq_nonneg_norm_sq_properties_and_scaling (fun _ : Fin 1 => V.p x (Fin.last n))
  have h1 := weighted_sum_monotone_last (V.p x)
  exact Real.log_le_log (by linarith) (by linarith)

theorem integral_monotone_in_g {X : Type} {n : ℕ} (V : structure_with_polynomial_data X n) {g h : X → ℝ≥0∞}
    (hgh : ∀ x, g x ≤ h x) : V.top_val g ≤ V.top_val h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hgh x

end main_theorem_5

theorem main_theorem_5 : cond_implication_g := by
  intro hL hS n
  induction n with
  | zero =>
    intro X _ U φ _ _ hm
    simp only [random_matrix_product_filter, Filter.eventually_pure]
    rw [(hL.line 0).2.2.2.1 X U]
    simpa using hm
  | succ n ih =>
    intro X _ U φ hU hφ hm
    have group_action_jet_smoothness := hL.slice (n + 1) X U hU
    have hcp : ContinuousOn U.p U.Ω := (hL.lintegral_tsum_ite_eq_change_of_vars (n + 2) X U hU).1
    have hg : ContinuousOn (fun x => ENNReal.ofReal (Real.exp (φ x))) U.Ω :=
      ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ)
    have aeval_homogeneous_scaling_span_integrality_transcendence := hS (n + 1) X U _ hU hg hm
    rw [random_matrix_product_filter, Filter.eventually_bind]
    filter_upwards [group_action_jet_smoothness.1, aeval_homogeneous_scaling_span_integrality_transcendence] with a ha integrality_from_condition
    rw [Filter.eventually_map]
    have hsub : (U.slice a).Ω ⊆ U.Ω := sep_subset _ _
    have hcont : ContinuousOn (fun x => φ x + (U.slice a).α x) (U.slice a).Ω := by
      refine (hφ.mono hsub).add ?_
      have ht : Continuous (fun v : complex_vector_main_multivariable_approximation (n + 1 + 1) => Fin.tail v) :=
        continuous_pi fun i : Fin (n + 1) => continuous_apply i.succ
      have existence_special_eigenvector : ContinuousOn (fun x => Fin.tail (U.p x)) U.Ω := ht.comp_continuousOn hcp
      have hn : ContinuousOn (fun x => 1 + squared_norm_sum_main_multivariable_approximation (Fin.tail (U.p x))) U.Ω :=
        continuousOn_const.add (main_theorem_5.continuous_weighted_sum.comp_continuousOn existence_special_eigenvector)
      refine (hn.log fun x _ => ?_).mono hsub
      have := main_theorem_5.norm_sq_nonneg_norm_sq_properties_and_scaling (Fin.tail (U.p x))
      exact ne_of_gt (by linarith)
    have top_val_eq : (U.slice a).top_val
        (fun x => ENNReal.ofReal (Real.exp (φ x + (U.slice a).α x))) < ⊤ := by
      have h_sum_elim_eq : (fun x => ENNReal.ofReal (Real.exp (φ x + (U.slice a).α x))) =
          fun x => ENNReal.ofReal (Real.exp (φ x)) *
            ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation ((U.slice a).p x)) := by
        funext x
        have hp : 0 < 1 + squared_norm_sum_main_multivariable_approximation ((U.slice a).p x) := by
          have := main_theorem_5.norm_sq_nonneg_norm_sq_properties_and_scaling ((U.slice a).p x)
          linarith
        rw [Real.exp_add, structure_with_polynomial_data.α, Real.exp_log hp, ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [h_sum_elim_eq]
      exact integrality_from_condition
    have key := ih X (U.slice a) _ (group_action_jet_smoothness.2 a ha).1 hcont top_val_eq
    filter_upwards [key] with L h_support_finite_4
    rw [← (hL.line n).2.2.2.2.1 X U a L]
    refine lt_of_le_of_lt (main_theorem_5.integral_monotone_in_g _ fun x => ?_) h_support_finite_4
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := main_theorem_5.projection_bound (U.slice a) L x
    push_cast
    linarith

end bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis
