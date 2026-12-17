import Proofs.bounded_growth_main_bundle

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.has_nat_size

open Set Filter Topology Metric
open integral_covering_and_lifting (small integrally_closed_curve_properties)
open diophantine_approximation_main_3 (reindexed_matrix_det to_nat_primrec positive_definite_integral_identity)
open integral_covering_and_lifting (small integrally_closed_curve_properties)
open diophantine_approximation_main_3 (reindexed_matrix_det to_nat_primrec positive_definite_integral_identity)

theorem chart_member_in_domain {B : Type} [TopologicalSpace B] {U : structure_with_polynomial_data B 1} {k : ℕ}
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
  intro _ alpha_is_integral hAB g n S₀ X _ U M ψ hg hU infimum_related_value group_convolution_form height_bounds_all k β e σ r hE
  have h_intro_b := chart_member_in_domain hE
  choose N E M' hM add_order_eq_n using fun i => height_bounds_all (σ i) (h_intro_b i)
  have hr_intro : ∀ x, (M x).cardinality_delta_norm_bounds = S₀ := fun x => (group_convolution_form x).1.1.2.2.2
  choose v cons_le_sum_pairs h_p_divides c hc0 gram_det_result using fun i =>
    hAB g n (N i) (E i) (M ∘ σ i) (M' i) hg (hM i) (fun s => by
      refine ⟨?_, (group_convolution_form (σ i s)).2⟩
      have h := (group_convolution_form (σ i s)).1
      simp only [Function.comp_apply, hr_intro]
      exact h)
  choose H hH using fun x =>
    ((alpha_is_integral.main_implication_13 g (M x).tostep_function_structure_matrix_step_filtration_foundations (group_convolution_form x).1.1.1 (group_convolution_form x).2).1)
  have hwt : ∀ x, ((∑ a, to_nat_primrec (M x).tostep_function_structure_matrix_step_filtration_foundations a : ℕ) : ℝ) = ((∑ i ∈ S₀, i : ℕ) : ℝ) := by
    intro x
    rw [(alpha_is_integral.cone_bound_implication_2 g (M x).tostep_function_structure_matrix_step_filtration_foundations (group_convolution_form x).1.1.1).2.2.1.1]
    exact_mod_cast congrArg (fun G => ∑ i ∈ G, i) (hr_intro x)
  obtain ⟨T, h, hT, height_product_bound, hbasis⟩ := alpha_is_integral.existence_of_etale_quotient_with_derivations g X U (fun x => (M x).tostep_function_structure_matrix_step_filtration_foundations) S₀ hg hU
    (fun x => ⟨(group_convolution_form x).1.1.1, (group_convolution_form x).1.1.2.2.1, hr_intro x, (group_convolution_form x).2⟩)
    (fun j w => infimum_related_value (Sum.inl (j, w)))
  have cone_witt_cond : ∀ (l : ℕ) t, ∃ ξ, U.monodromy_around_circle ξ ∧ (∀ x ∈ U.fiber_of_p t, ξ x = 1) ∧
      U.top_val (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l /
        (1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation (U.p x)) ^ 2)) < ⊤ :=
    fun l => alpha_is_integral.weighted_det_integrability g l X (X × ℂ × ℂ) U T Prod.fst h H hT height_product_bound
      (fun x hx => hbasis x hx (H x) (hH x))
  set b : Fin k → ℝ := fun i => (E i : ℝ) / N i with hb
  have ideal_restriction_norm_bound : ∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      c * ‖s‖ ^ (2 * (((∑ i ∈ S₀, i : ℕ) : ℝ) * b i - v i)) ≤ (H (σ i s)).det.re := by
    intro i
    refine ⟨c i, hc0 i, ?_⟩
    filter_upwards [gram_det_result i] with s hs
    have := hs (H (σ i s)) (hH (σ i s))
    simpa [hwt, hb] using this
  have hP := alpha_is_integral.positive X U k β e σ r (fun x => (H x).det.re)
    (fun i => ((∑ i ∈ S₀, i : ℕ) : ℝ) * b i - v i) hU hE ideal_restriction_norm_bound cone_witt_cond
  refine ⟨b, v, ?_, fun i => ⟨cons_le_sum_pairs i, ?_, fun p => ?_⟩⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hP
    push_cast at hP ⊢
    linarith
  · have := add_order_eq_n i
    simpa [hb, neg_div] using this
  · simpa [hb] using h_p_divides i p

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.has_nat_size
