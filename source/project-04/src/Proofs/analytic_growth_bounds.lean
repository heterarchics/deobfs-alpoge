import Proofs.maximum_principle_inequality
import Proofs.cauchy_schwarz_maximum
import Proofs.aux_fn_analytic_growth

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace maximum_principle_auxiliary

variable {T : Finset ℂ} {u : ℂ → ℝ}

private theorem continuous_at_product_of_analytic {k : ℕ} {f : Fin k → ℂ → ℂ} {s : ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) s) :
    ContinuousAt (le_sq_bound f) s :=
  tendsto_finsetSum Finset.univ fun i _ => ((hf i).continuousAt.norm).tendsto.pow 2

private theorem norm_bound_on_unit_circle {N : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    ‖product_over_roots_divided T N z‖ ^ 2 ≤ (∏ t ∈ T, (1 + ‖t‖)) ^ 2 := by
  rw [product_over_roots_divided, norm_div, norm_pow, hz, one_pow, div_one, norm_prod]
  gcongr with t ht
  exact (norm_sub_le _ _).trans (by rw [hz])

private theorem growth_bound_on_closed_set {m : ℕ} {b C : ℝ} (hT : ∀ s ∈ T, 1 < ‖s‖)
    (hloc : ∀ s ∉ T, ∃ (k : ℕ) (f : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (f i) s) ∧ ∀ᶠ z in 𝓝 s, u z = le_sq_bound f z)
    (hnn : ∀ s ∉ T, 0 ≤ u s) (hC : ∀ s ∉ T, u s ≤ C * (1 + ‖s‖ ^ 2) ^ m) (corollary_Q : 0 ≤ b)
    (hb : ∀ s, ‖s‖ = 1 → u s ≤ b) (k : ℕ) {s : ℂ} (hs : 1 ≤ ‖s‖) :
    u s ^ k * ‖product_over_roots_divided T (m * k) s‖ ^ 2 ≤ b ^ k * (∏ t ∈ T, (1 + ‖t‖)) ^ 2 := by
  have hcont : ∀ z ∉ T, ContinuousAt (fun z => u z ^ k) z := fun z hz => by
    obtain ⟨r, f, hf, he⟩ := hloc z hz
    exact ((continuous_at_product_of_analytic hf).congr (he.mono fun _ h => h.symm)).pow k
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ z ∉ T, |u z ^ k| ≤ C ^ k * (1 + ‖z‖ ^ 2) ^ (m * k) := fun z hz => by
    rw [abs_of_nonneg (pow_nonneg (hnn z hz) k), pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (hnn z hz) (hC z hz) k
  refine maximum_principle_complex_half_plane (v := fun z => u z ^ k * ‖product_over_roots_divided T (m * k) z‖ ^ 2) (by positivity)
    (continuous_on_w_times_aux_sq hcont homogeneous_poly_eval_bound_galois_valuation_analytic_structure) (tendsto_zero_w_times_aux_sq homogeneous_poly_eval_bound_galois_valuation_analytic_structure) ?_ ?_ hs
  · intro z hz hpos hmax
    have hypothesis_z : z ∉ T := fun h => by
      simp [product_over_roots_divided, Finset.prod_eq_zero h (sub_self z)] at hpos
    obtain ⟨r, f, hf, he⟩ := hloc z hypothesis_z
    have norm_nonneg_z : z ≠ 0 := fun h => by
      rw [h, norm_zero] at hz
      exact absurd hz (by norm_num)
    exact local_max_implies_constant (k := k) hf (aux_fn_analytic_at_nonzero norm_nonneg_z) (he.mono fun y hy => by rw [hy]) hpos hmax
  · intro z hz
    have hypothesis_z : z ∉ T := fun h => (hT z h).ne' hz
    exact mul_le_mul (pow_le_pow_left₀ (hnn z hypothesis_z) (hb z hz) k) (norm_bound_on_unit_circle hz) (by positivity)
      (by positivity)

end maximum_principle_auxiliary

open maximum_principle_auxiliary in
theorem analytic_growth_bound_main_result : analytic_growth_bound_covering_map_analytic_foundations := by
  intro T u m b C hT hloc hC hb s hs h1
  have hnn : ∀ z ∉ T, 0 ≤ u z := fun z hz => by
    obtain ⟨r, f, -, he⟩ := hloc z hz
    rw [he.self_of_nhds]
    exact cone_squared_norm_nonnegativity _
  have corollary_Q : 0 ≤ b := (hnn 1 fun h => by simpa using hT 1 h).trans (hb 1 norm_one)
  have hP : 0 < ‖∏ t ∈ T, (s - t)‖ :=
    norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun t ht => sub_ne_zero.2 fun h => hs (h ▸ ht))
  have hs0 : 0 < ‖s‖ := one_pos.trans_le h1
  refine power_inequality_implies_base_inequality (K := (∏ t ∈ T, (1 + ‖t‖)) ^ 2 * (‖s‖ ^ (T.card + 1)) ^ 2 / ‖∏ t ∈ T, (s - t)‖ ^ 2)
    (by positivity) fun k => ?_
  have h := growth_bound_on_closed_set hT hloc hnn hC corollary_Q hb k h1
  rw [product_over_roots_divided, norm_div, norm_pow, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine h.trans_eq ?_
  ring

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
