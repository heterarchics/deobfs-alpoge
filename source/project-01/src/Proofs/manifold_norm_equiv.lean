import Proofs.manifold_chart_structure
import Proofs.compact_positive_equivalence

noncomputable section
open Filter Topology Complex MeasureTheory
namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem manifold_bundle_hypotheses_imply_norm_equivalence : base_hypotheses_spectral_sl2_analytic_3 → smooth_and_lifting_property → rep_bundle_conditions → endomorphism_bundle_conditions → regularity_conditions := by
  intro l d1 d2 d3 n V _ _ _ G Z
  obtain ⟨c1, -, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, -⟩ := d1 n Z
  obtain ⟨-, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, -⟩ := d3 n V G Z
  obtain ⟨g1, g2, -, -, integer_null_vector_existence_result, -⟩ := l.G2 n V G
  have sσ := symplectic_action_implies_matrix_en (fun x => G.σ (Z.g x)) (by simp)
  have gp := fun x => (l.germ_at_zero n).2.1 _ (Z.pos x)
  have g_at_base : ∀ x, (Z.g x).det ≠ 0 := fun x z => (gp x).1.ne' (by rw [z, zero_re])
  have linear_map_precompose_q : ∀ (u v : Z.M → V) (c : refined_local_solution_data n Z.M) y, G.q (G.rep u c y) (G.rep v c y) = ((toP c y).det : ℝ) * G.q (u (c.symm y)) (v (c.symm y)) := fun u v c y => integer_null_vector_existence_result _ _ _
  have continuous_sum_fderiv_complex_part_sq : ∀ c : refined_local_solution_data n Z.M, smooth_chart_with_positive_determinant c → ∀ y ∈ c.target, ContinuousAt (fun z => (toP c z).det * (Z.g (c.symm z)).det.re) y := fun c s y m => by
    obtain ⟨c', h, m', -⟩ := sσ (c.symm y)
    have a := (four_element_fin_vector c c' s (c1 c' h).1 _ ⟨c.map_target m, m'⟩).1
    rw [c.right_inv m] at a
    have b : ContinuousAt (pull_map Z.g c') (c' (c.symm y)) :=
      continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => ((bound_on_bind_one_pow_height_bound_parameters c' h _ (c'.map_source m')).2.1 j k).continuousAt
    have box_power : ContinuousAt (fun z => (sqrt_eight_lambda_eta c c' z).det) y := ContinuousLinearMap.continuous_det.continuousAt.comp (a.continuousAt_fderiv (by simp))
    have box_scalar_multiple : ContinuousAt (fun z => (pull_map Z.g c' (c' (c.symm z))).det.re) y :=
      (continuous_re.comp continuous_id.matrix_det).continuousAt.comp (ContinuousAt.comp (f := c' ∘ c.symm) b a.continuousAt)
    refine (box_power.mul box_scalar_multiple).congr ?_
    filter_upwards [c.open_target.mem_nhds m, (c.continuousAt_symm m).eventually (c'.open_source.mem_nhds m')] with z term_one_x total_scale
    have e := (four_element_fin_vector c c' s (c1 c' h).1 _ ⟨c.map_target term_one_x, total_scale⟩).2.2.1
    rw [c.right_inv term_one_x] at e
    have e' : (toP c z).det = (toP c' (c' (c.symm z))).det * (sqrt_eight_lambda_eta c c' z).det := by
      rw [e]
      exact LinearMap.det_comp _ _
    show (sqrt_eight_lambda_eta c c' z).det * (pull _ _).det.re = _
    rw [(((l.germ_at_zero n).1 _ ((c1 c' h).2 _ (c'.map_source total_scale)).1).2.2.2.2.2 _).2.2.1, c'.left_inv total_scale, re_ofReal_mul, e']
    ring
  refine ⟨fun u v coeff_map_sum transition_matrix_entry => ?_, fun c K s k sub => ?_⟩
  · have cF : Continuous fun x => G.q (u x) (v x) / (Z.g x).det := continuous_iff_continuousAt.2 fun x => by
      obtain ⟨c, h, m, -⟩ := coeff_map_sum x
      have s := (c1 c h).1
      have m' := c.map_source m
      have a : ContinuousAt (fun y => G.q (G.rep u c y) (G.rep v c y) / (((toP c y).det * (Z.g (c.symm y)).det.re : ℝ) : ℂ)) (c x) :=
        ((G.q.continuous.continuousAt.comp (((d2 n V G Z).2.2.1 u coeff_map_sum).2 c s _ m').1.continuousAt).clm_apply (((d2 n V G Z).2.2.1 v transition_matrix_entry).2 c s _ m').1.continuousAt).div
          (continuous_ofReal.continuousAt.comp (continuous_sum_fderiv_complex_part_sq c s _ m')) (ofReal_ne_zero.2 (mul_pos (matrix_divisibility_implies_subspace_preservation c s _ m').2.2 (gp _).1).ne')
      refine (a.comp (c.continuousAt m)).congr ?_
      filter_upwards [c.open_source.mem_nhds m] with z term_one_x
      rw [Function.comp_apply, linear_map_precompose_q, c.left_inv term_one_x, ofReal_mul, ← (gp z).2.1, mul_div_mul_left _ _ (ofReal_ne_zero.2 (matrix_divisibility_implies_subspace_preservation c s _ (c.map_source term_one_x)).2.2.ne')]
    refine ⟨cF, fun μ hμ c s A a m => (hμ.2.2 c s _ cF A a m).trans (congrArg _ (funext fun y => ?_))⟩
    rw [linear_map_precompose_q, mul_assoc, mul_div_cancel₀ _ (g_at_base _)]
  have e : ∀ y ∈ K, ∀ u : Z.M → V, (G.q (G.rep u c y) (G.bundle_endomorphism_rep (fun x => G.σ (Z.g x)) c y (G.rep u c y))).re =
      (toP c y).det * (G.q (u (c.symm y)) (G.σ (Z.g (c.symm y)) (u (c.symm y)))).re := fun y m u => by
    rw [← ((t2 c s y (sub m)).1 _).2.1 u, linear_map_precompose_q, re_ofReal_mul]
  obtain ⟨C, C0, h⟩ := compact_form_uniform_bounds.swap_sum_components G.q k (S := G.bundle_endomorphism_rep (fun x => G.σ (Z.g x)) c) (fun y m => (((t2 c s y (sub m)).1 _).1 sσ).continuousAt.continuousWithinAt)
    (fun y m => (continuous_sum_fderiv_complex_part_sq c s y (sub m)).continuousWithinAt) (fun y m => mul_pos (matrix_divisibility_implies_subspace_preservation c s y (sub m)).2.2 (gp _).1) fun y m r poly_f => by
      have a : G.rep (fun _ : Z.M => G.Γ (continuous_linear_map c y) r) c y = r := by
        show (G.Γ (toP c y) * G.Γ (continuous_linear_map c y)) r = r
        rw [← g2, (matrix_divisibility_implies_subspace_preservation c s y (sub m)).2.1, g1]
        rfl
      have b := e y m fun _ => G.Γ (continuous_linear_map c y) r
      rw [a] at b
      rw [b]
      exact mul_pos (matrix_divisibility_implies_subspace_preservation c s y (sub m)).2.2 ((l.dvr_uniformizer_order n V G _ (Z.pos _)).2.2.1 _ fun z => poly_f (a.symm.trans ((congrArg (G.Γ (toP c y)) z).trans (map_zero _))))
  refine ⟨C, C0, fun y m => ⟨fun u => ?_, (h y m).2⟩⟩
  have := (h y m).1 (G.rep u c y)
  rw [e y m, mul_div_mul_left _ _ (matrix_divisibility_implies_subspace_preservation c s y (sub m)).2.2.ne', ← div_ofReal_re, ← (gp _).2.1] at this
  exact this

end ideal_saturation_main_theorems.spectral_sl2_analytic
