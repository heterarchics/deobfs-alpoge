import Proofs.hahn_series_algebra_map
import Proofs.laurent_pole_approximation

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

theorem chart_center_in_domain {B : Type} [TopologicalSpace B] {U : structure_with_polynomial_data B 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → B} {r : ℝ} (hE : U.chart_parametrization_condition β e σ r)
    (i : Fin k) : U.power_series_interpolation_condition (σ i) := by
  obtain ⟨hr, -, hσ, -⟩ := hE
  obtain ⟨he, -, hcont, hmem⟩ := hσ i
  have hopen : IsOpen (punctured_disk (e i) r) :=
    isOpen_ne.inter (isOpen_lt (continuous_norm.pow _) continuous_const)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ punctured_disk (e i) r := by
    have h0 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ (e i) < r :=
      ((continuous_norm.pow (e i)).continuousAt).eventually_lt continuousAt_const
        (by simpa [zero_pow he.ne'] using hr)
    filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with s hs hs'
    exact ⟨hs', hs⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with s hs
    exact ⟨hcont.continuousAt (hopen.mem_nhds hs), (hmem s hs).1⟩
  · intro j
    rw [Fin.fin_one_eq_zero j]
    have h_meromorphic_on : MeromorphicAt (fun s => branch_map (β i) (e i) s) 0 := by
      cases hb : β i with
      | none =>
        simp only [branch_map, Option.elim]
        exact ((analyticAt_id.pow (e i)).meromorphicAt).inv
      | some b =>
        simp only [branch_map, Option.elim]
        exact (analyticAt_const.add (analyticAt_id.pow (e i))).meromorphicAt
    refine h_meromorphic_on.congr ?_
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with s hs
    exact ((hmem s hs).2).symm

theorem prop_implication_chain_p_holds_main_theorem_bundle : box_twist_implies_growth_exponent_bound := by
  intro _ h_norm_bound_4 bound_result_2 hAB h_last_hyp_4 hPos h_intro_bound g B _ U C G ψ k β e σ r hU hE hNF
  have h_intro_b := chart_center_in_domain hE
  choose N E C' infimum_related_value add_order_eq_n using fun i => hNF.model (σ i) (h_intro_b i)
  choose v cons_le_sum_pairs h_deg c hc0 gram_det_result using fun i =>
    hAB g (N i) (E i) (C ∘ σ i) (C' i) hNF.pos (infimum_related_value i) (fun s =>
      ⟨(hNF.fibre (σ i s)).1, (hNF.fibre (σ i s)).2.1, (hNF.fibre (σ i s)).2.2.1,
        ((hNF.fibre (σ i s)).2.2.2.1.trans (hNF.fibre (σ i 0)).2.2.2.1.symm),
        (hNF.fibre (σ i s)).2.2.2.2⟩)
  choose H hH using fun x => ((bound_result_2 g (C x) (hNF.fibre x).1 (hNF.fibre x).2.2.2.2).1)
  have hwt : ∀ x, ((∑ a, to_nat_primrec (C x) a : ℕ) : ℝ) = ((∑ i ∈ G, i : ℕ) : ℝ) := by
    intro x
    rw [(h_norm_bound_4 g (C x) (hNF.fibre x).1).2.2.1.1, (hNF.fibre x).2.2.2.1]
  obtain ⟨T, h, hT, height_product_bound, hbasis⟩ := h_intro_bound g B U C G hNF.pos hU
    (fun x => ⟨(hNF.fibre x).1, (hNF.fibre x).2.2.1, (hNF.fibre x).2.2.2.1,
      (hNF.fibre x).2.2.2.2⟩) hNF.weakly_differentiable_of_norm_bounded
  have cone_witt_cond : ∀ (l : ℕ) t, ∃ ξ, U.monodromy_around_circle ξ ∧ (∀ x ∈ U.fiber_of_p t, ξ x = 1) ∧
      U.top_val (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l / (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ 2)) < ⊤ :=
    fun l => h_last_hyp_4 g l B (B × ℂ × ℂ) U T Prod.fst h H hT height_product_bound (fun x hx => hbasis x hx (H x) (hH x))
  set b : Fin k → ℝ := fun i => (E i : ℝ) / N i with hb
  have ideal_restriction_norm_bound : ∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      c * ‖s‖ ^ (2 * (((∑ i ∈ G, i : ℕ) : ℝ) * b i - v i)) ≤ (H (σ i s)).det.re := by
    intro i
    refine ⟨c i, hc0 i, ?_⟩
    filter_upwards [gram_det_result i] with s hs
    have := hs (H (σ i s)) (hH (σ i s))
    simpa [hwt, hb] using this
  have hP := hPos B U k β e σ r (fun x => (H x).det.re)
    (fun i => ((∑ i ∈ G, i : ℕ) : ℝ) * b i - v i) hU hE ideal_restriction_norm_bound cone_witt_cond
  refine ⟨b, v, ?_, fun i => ⟨cons_le_sum_pairs i, ?_, fun j w => ?_⟩⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hP
    linarith
  · have := add_order_eq_n i
    simpa [hb, neg_div] using this
  · simpa [hb] using h_deg i j w

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
