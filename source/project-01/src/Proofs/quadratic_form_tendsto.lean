import Proofs.product_manifold_charts

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ideal_saturation_main_theorems.spectral_sl2_analytic.quadratic_form_integral_limit
variable {n : ℕ}

theorem quadratic_form_nonneg_on_possemidef {g : sq_matrix n} (h : g.PosSemidef) (w : E n) : 0 ≤ quadratic_form_re g w := by
  have h1 := h.dotProduct_mulVec_nonneg (star w)
  rw [star_star] at h1
  exact (Complex.nonneg_iff.1 h1).1

theorem quadratic_form_linearity_in_first_arg (g g' : sq_matrix n) (ε : ℝ) (w : E n) : quadratic_form_re (g + (ε : ℂ) • g') w = quadratic_form_re g w + ε * quadratic_form_re g' w := by
  unfold quadratic_form_re
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re, smul_eq_mul,
    Complex.re_ofReal_mul]

theorem limsup_ratio {Z : compact_riemannian_manifold_data n} (μ : Measure Z.M) [IsFiniteMeasure μ] {u : ℝ × Z.M → ℝ} (h : Continuous u) :
    Tendsto (fun ε : ℝ => ∫ x, u (ε, x) ∂μ) (𝓝[>] 0) (𝓝 (∫ x, u (0, x) ∂μ)) := by
  have h1 := continuous_parametric_integral_of_continuous (μ := μ) (f := fun (ε : ℝ) (x : Z.M) => u (ε, x)) h isCompact_univ
  simp only [Measure.restrict_univ] at h1
  exact (h1.tendsto 0).mono_left nhdsWithin_le_nhds

end ideal_saturation_main_theorems.spectral_sl2_analytic.quadratic_form_integral_limit
