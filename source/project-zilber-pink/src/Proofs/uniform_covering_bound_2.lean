import Mathlib
import Proofs.analytic_closure_props
set_option autoImplicit false

namespace bilinear_form_shift_operator

open Complex Filter Topology

theorem uniform_covering_bound_finite_family_holds : height_bound_thue_siegel := by
  intro ι _ _ E J f g hf hg hfg
  by_contra kernel_nonzero
  obtain ⟨rational_in_zmultiples_implies_zero, hg0⟩ := not_or.mp kernel_nonzero
  obtain ⟨q, hq⟩ : ∃ q, f q ≠ 0 := by simpa using Function.ne_iff.mp rational_in_zmultiples_implies_zero
  obtain ⟨q', hq'⟩ : ∃ q', g q' ≠ 0 := by simpa using Function.ne_iff.mp hg0
  set w := q' - q with hw
  set e : ℂ → ℂ := fun t => exp ((Real.pi * ‖t‖ ^ 2 * norm_sq_of_bounded_degree E J w / 2 : ℝ) : ℂ) with he
  set F : ℂ → ℂ := fun t => structure_morphism_data E q f (cons_bit J t w) * e t with hF
  set G : ℂ → ℂ := fun t => structure_morphism_data E q g (cons_bit J t w) * e t with hG
  have h_exists_f : Differentiable ℂ F := hf.matrix_eq_entrywise q w
  have h_log_height_bound_11 : Differentiable ℂ G := hg.matrix_eq_entrywise q w
  have hFG : ∀ t, F t * G t = 0 := by
    intro t
    have h := hfg (cons_bit J t w + q)
    calc F t * G t
        = (f (cons_bit J t w + q) * g (cons_bit J t w + q)) * (exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E q (cons_bit J t w) / 2) * e t) ^ 2 := by
          simp only [hF, hG, structure_morphism_data]
          ring
      _ = 0 := by rw [h, zero_mul]
  have hF0 : F 0 ≠ 0 := by
    have hcs : cons_bit J 0 w = 0 := by simp [cons_bit]
    simp only [hF, he, structure_morphism_data, hcs, zero_add]
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) hq) (exp_ne_zero _)
  have wronskian_valuation_bounds : G 1 ≠ 0 := by
    have hcs : cons_bit J 1 w = w := by simp [cons_bit]
    have hq'' : w + q = q' := by simp [hw]
    simp only [hG, he, structure_morphism_data, hcs, hq'']
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) hq') (exp_ne_zero _)
  have h_map_eq_taylor : G =ᶠ[𝓝 0] 0 := by
    filter_upwards [h_exists_f.continuous.continuousAt.eventually_ne hF0] with t ht
    exact (mul_eq_zero.mp (hFG t)).resolve_left ht
  have analytic_at_g : AnalyticOnNhd ℂ G Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr h_log_height_bound_11
  exact wronskian_valuation_bounds (analytic_at_g.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) h_map_eq_taylor (Set.mem_univ 1))

end bilinear_form_shift_operator
