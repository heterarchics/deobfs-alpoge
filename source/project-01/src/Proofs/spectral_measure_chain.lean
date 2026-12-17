import Proofs.manifold_chart_structure
import Proofs.chart_measure_invariance

noncomputable section

open Filter Topology MeasureTheory
open scoped ContDiff

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem triple_implication_chain_spectral_sl2_analytic : base_hypotheses_spectral_sl2_analytic_3 → smooth_and_lifting_property → endomorphism_bundle_conditions → exists_measure := by
  intro L ch drop_prefix_x n Z
  obtain ⟨m, ⟨G⟩⟩ := L.ideal_dimension_formula n
  obtain ⟨c1, -, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, -⟩ := ch n Z
  have := ultraproduct_germs_and_hyperfilter.volume_is_add_haar_measure n
  have g := fun x => (L.germ_at_zero n).2.1 _ (Z.pos x)
  obtain ⟨μ, a, b, h⟩ := ultraproduct_germs_and_hyperfilter.atom_2 volume (smooth_chart_with_positive_determinant (n := n) (M := Z.M)) (fun c y => (toP c y).det * (Z.g (c.symm y)).det.re)
    (fun c s y p => mul_pos (matrix_divisibility_implies_subspace_preservation c s y p).2.2 (g _).1) (fun x => ⟨_, (c1 _ (Z.c_prime_is_valid x)).1, mem_chart_source _ x, by
      refine (ultraproduct_germs_and_hyperfilter.continuous_at_det_re_of_matrix fun j k => (((drop_prefix_x n _ G Z).2.2.1 _ (Z.c_prime_is_valid x) _ (mem_chart_target _ x)).2.1 j k).continuousAt).congr ?_
      filter_upwards [chart_target_mem_nhds (E n) x] with y p
      rw [pull_map, (((L.germ_at_zero n).1 _ ((c1 _ (Z.c_prime_is_valid x)).2 y p).1).2.2.2.2.2 _).2.2.1, Complex.re_ofReal_mul]⟩)
    fun c c' s s' x p => by
      obtain ⟨d, e, f, -⟩ := four_element_fin_vector c c' s s' x p
      refine ⟨d.of_le (by exact_mod_cast le_top), ?_⟩
      change (toP c (c x)).det * (Z.g (c.symm (c x))).det.re = |(sqrt_eight_lambda_eta c c' (c x)).det| * ((toP c' (c' x)).det * (Z.g (c'.symm (c' x))).det.re)
      rw [f, ultraproduct_germs_and_hyperfilter.det_mul_continuous_linear_map, c.left_inv p.1, c'.left_inv p.2, abs_of_pos e]
      ring
  refine ⟨μ, a, b, fun c s F hF A p q => (h c s F hF A p q).trans (congrArg _ (funext fun y => ?_))⟩
  rw [Complex.ofReal_mul, ← (g _).2.1]

end ideal_saturation_main_theorems.spectral_sl2_analytic
