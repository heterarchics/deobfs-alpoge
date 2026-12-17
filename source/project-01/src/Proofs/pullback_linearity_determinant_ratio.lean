import Proofs.product_manifold_charts
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace pullback_linearity
variable {n : ℕ}

theorem pull_additivity (A : E n →L[ℝ] E n) (g g' : sq_matrix n) (a : ℂ) : pull A (g + a • g') = pull A g + a • pull A g' := by
  simp only [pull, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem rep_add {Z : compact_riemannian_manifold_data n} (g g' : Z.M → sq_matrix n) (a : ℂ) (c : refined_local_solution_data n Z.M) (y : E n) :
    pull_map (fun x => g x + a • g' x) c y = pull_map g c y + a • pull_map g' c y := pull_additivity _ _ _ _

theorem boltzmann_factor (C : extended_hypotheses_spectral_sl2_analytic_3) {Z : compact_riemannian_manifold_data n} (g g' : Z.M → sq_matrix n) {c : refined_local_solution_data n Z.M} (hc : complex_differentiable_chart c) {x : Z.M} (hx : x ∈ c.source) :
    (pull_map g c (c x)).det.re / (pull_map g' c (c x)).det.re = (g x).det.re / (g' x).det.re := by
  obtain ⟨-, -, -, -, -, height_plus_one_le_two_pow_bit⟩ := (C.germ_at_zero n).1 _ (((C.D1 n Z).1 c hc).2 _ (c.map_source hx)).1
  have pos : 0 < (toP c (c x)).det := ((C.D1 n Z).2.2.1 c ((C.D1 n Z).1 c hc).1 _ (c.map_source hx)).2.2
  rw [pull_map, pull_map, c.left_inv hx, (height_plus_one_le_two_pow_bit _).2.2.1, (height_plus_one_le_two_pow_bit _).2.2.1, re_ofReal_mul, re_ofReal_mul, mul_div_mul_left _ _ pos.ne']

end pullback_linearity

theorem implies_spectral_sl2_analytic_2 : extended_hypotheses_spectral_sl2_analytic_3 → continuous_determinant_ratio := fun C n Z γ h => by
  refine continuous_iff_continuousAt.2 fun q => ?_
  obtain ⟨c, hc, hx, hγ⟩ := h q.2
  obtain ⟨m, ⟨G⟩⟩ := C.ideal_dimension_formula n
  obtain ⟨p, s, -⟩ := (C.ring_hom_valuation_descend n _ G Z).2.2.1 c hc _ (c.map_source hx)
  have h1 : ContinuousAt (pull_map Z.g c) (c q.2) :=
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (s j k).continuousAt
  have h2 : ContinuousAt (fun q : ℝ × Z.M => c q.2) q :=
    ContinuousAt.comp (g := c) (c.continuousAt hx) continuous_snd.continuousAt
  have h0 : Continuous fun g : sq_matrix n => g.det.re := Complex.continuous_re.comp continuous_id.matrix_det
  have h3 : ContinuousAt (fun q : ℝ × Z.M => pull_map Z.g c (c q.2)) q :=
    ContinuousAt.comp (g := pull_map Z.g c) (f := fun q : ℝ × Z.M => c q.2) h1 h2
  have h4 : ContinuousAt (fun q : ℝ × Z.M => pull_map γ c (c q.2)) q :=
    ContinuousAt.comp (g := pull_map γ c) (f := fun q : ℝ × Z.M => c q.2) hγ h2
  have h5 : ContinuousAt (fun q : ℝ × Z.M => ((q.1 : ℝ) : ℂ)) q := (continuous_ofReal.comp continuous_fst).continuousAt
  have reduction_coordinate_height_dichotomy : ContinuousAt (fun q : ℝ × Z.M => (pull_map γ c (c q.2) + (q.1 : ℂ) • pull_map Z.g c (c q.2)).det.re /
      (pull_map Z.g c (c q.2)).det.re) q :=
    (h0.continuousAt.comp (h4.add (h5.smul h3))).div (h0.continuousAt.comp h3) ((C.germ_at_zero n).2.1 _ p).1.ne'
  refine reduction_coordinate_height_dichotomy.congr ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx)] with u hu
  rw [← pullback_linearity.rep_add]
  exact pullback_linearity.boltzmann_factor C _ _ hc hu

end ideal_saturation_main_theorems.spectral_sl2_analytic
