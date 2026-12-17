import Proofs.sum_sq_norms_properties

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace maximum_principle_auxiliary

private theorem cauchy_schwarz_inequality_maximum_principle_auxiliary {r : ℕ} (f : Fin r → ℂ → ℂ) (z s : ℂ) :
    ‖∑ i, f i z * (starRingEnd ℂ) (f i s)‖ ^ 2 ≤ max_abs_value f s * max_abs_value f z := by
  rw [mul_comm]
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖f i z‖) fun i => ‖f i s‖)
  gcongr
  simpa using norm_sum_le Finset.univ fun i => f i z * (starRingEnd ℂ) (f i s)

private theorem norm_sum_conjugate_product_identity {r : ℕ} (f : Fin r → ℂ → ℂ) (s : ℂ) :
    ‖∑ i, f i s * (starRingEnd ℂ) (f i s)‖ = max_abs_value f s := by
  have h : ∑ i, f i s * (starRingEnd ℂ) (f i s) = (max_abs_value f s : ℝ) := by
    simp [max_abs_value, squared_norm_sum_main_multivariable_approximation, Complex.mul_conj']
  rw [h, Complex.norm_real]
  exact Real.norm_of_nonneg (cone_squared_norm_nonnegativity _)

theorem local_max_implies_constant {r k : ℕ} {f : Fin r → ℂ → ℂ} {g : ℂ → ℂ} {v : ℂ → ℝ} {s : ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) s) (hg : AnalyticAt ℂ g s) (frame_derivative_formula : ∀ᶠ z in 𝓝 s, v z = max_abs_value f z ^ k * ‖g z‖ ^ 2)
    (hpos : 0 < v s) (hmax : IsLocalMax v s) : ∀ᶠ z in 𝓝 s, v z = v s := by
  set G : ℂ → ℂ := fun z => (∑ i, f i z * (starRingEnd ℂ) (f i s)) ^ k * g z with hG
  have hs := frame_derivative_formula.self_of_nhds
  have hA : 0 < max_abs_value f s ^ k := pos_of_mul_pos_left (hs ▸ hpos) (sq_nonneg _)
  have hle : ∀ᶠ z in 𝓝 s, ‖G z‖ ^ 2 ≤ max_abs_value f s ^ k * v z := by
    filter_upwards [frame_derivative_formula] with z hz
    rw [hz, hG, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm k, pow_mul, ← mul_assoc, ← mul_pow]
    gcongr
    exact cauchy_schwarz_inequality_maximum_principle_auxiliary f z s
  have heq : ‖G s‖ ^ 2 = max_abs_value f s ^ k * v s := by
    rw [hs, hG, norm_mul, norm_pow, norm_sum_conjugate_product_identity]
    ring
  have w_analytic_at : AnalyticAt ℂ G s :=
    ((Finset.analyticAt_fun_sum _ fun i _ => (hf i).mul analyticAt_const).pow k).mul hg
  have measurable_g : IsLocalMax (norm ∘ G) s := by
    filter_upwards [hle, hmax] with z h1 h2
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    exact h1.trans (heq ▸ mul_le_mul_of_nonneg_left h2 hA.le)
  filter_upwards [Complex.norm_eventually_eq_of_isLocalMax
    (w_analytic_at.eventually_analyticAt.mono fun z hz => hz.differentiableAt) measurable_g, hle, hmax] with z h1 h2 h3
  rw [h1, heq] at h2
  exact le_antisymm h3 (le_of_mul_le_mul_left h2 hA)

end maximum_principle_auxiliary

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
