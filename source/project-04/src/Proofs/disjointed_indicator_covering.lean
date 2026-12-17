import Proofs.chart_change_of_variables
import Proofs.open_cover_integral

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace chart_change_of_variables_cover

private theorem disjointed_indicator_sum_eq_value {X : Type} {N : ℕ → Set X} (F : X → ℝ≥0∞) {x : X} (hx : x ∈ ⋃ k, N k) :
    ∑' k, (disjointed N k).indicator F x = F x := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (iUnion_disjointed (f := N) ▸ hx)
  rw [tsum_eq_single k fun j hj => indicator_of_notMem
    (fun h => Set.disjoint_left.1 (disjoint_disjointed N hj) h hk) F, indicator_of_mem hk]

end chart_change_of_variables_cover

open chart_change_of_variables_cover in
theorem term_gtbeof : covering_implies_integral_change_of_variables := by
  intro sh upper_half_digit _ n X _ U V J hU h g hg
  borelize X
  obtain ⟨N, is_open_n, h_n_ne_zero, hN⟩ := finite_ball_covering sh upper_half_digit hU.1 h
  have hA : ∀ k, MeasurableSet (disjointed N k) := MeasurableSet.disjointed fun k => (is_open_n k).measurableSet
  have hVU : V.Ω ⊆ U.Ω := refinement_domain_subset h
  have mem_v_all : ∀ k, disjointed N k ∩ U.Ω ⊆ V.Ω := fun k => by
    obtain ⟨O, σ, -, hV, -, hs⟩ := hN k
    exact ((inter_subset_inter_left _ (disjointed_subset N k)).trans hs).trans hV.image_subset
  have left_kernel_of_one_minus_eps : ContinuousOn J V.Ω := (sh n X V h.1).2.2.2.2.2.1 J h.2.2.2.2.1.1
  have hF : ContinuousOn (fun x => ‖J x‖ₑ ^ 2 * g x) V.Ω :=
    ((ENNReal.continuous_pow 2).comp_continuousOn left_kernel_of_one_minus_eps.enorm).ennreal_mul hg
      (fun x hx => Or.inl (pow_ne_zero 2 (enorm_ne_zero.2 (h.2.2.2.2.2.1 x hx))))
      fun x _ => Or.inr (ENNReal.pow_ne_top enorm_ne_top)
  have span_power : ∀ k, V.top_val ((disjointed N k).indicator g) =
      U.top_val ((disjointed N k).indicator fun x => ‖J x‖ₑ ^ 2 * g x) := fun k => by
    obtain ⟨O, σ, hσ, hV, hi, hs⟩ := hN k
    have key := chart_change_of_variables h hσ hV hi (G := (disjointed N k ∩ U.Ω).indicator g) fun x hx =>
      indicator_of_notMem (fun hx' => hx (hs ⟨disjointed_subset N k hx'.1, hx'.2⟩)) g
    refine (integral_cong_on_eq_on fun x hx => ?_).trans (key.trans (integral_cong_on_eq_on fun x hx => ?_))
    · by_cases hk : x ∈ disjointed N k <;> simp [hk, hVU hx]
    · by_cases hk : x ∈ disjointed N k <;> simp [hk, hx]
  calc V.top_val g = V.top_val fun x => ∑' k, (disjointed N k).indicator g x :=
        integral_cong_on_eq_on fun x hx => (disjointed_indicator_sum_eq_value g (h_n_ne_zero hx)).symm
    _ = ∑' k, V.top_val ((disjointed N k).indicator g) :=
        countable_sum_integral_exchange upper_half_digit h.1 fun k => measurable_indicator_continuous (hA k) (hg.mono inter_subset_right)
    _ = U.top_val fun x => ∑' k, (disjointed N k).indicator (fun x => ‖J x‖ₑ ^ 2 * g x) x := by
        rw [tsum_congr span_power,
          countable_sum_integral_exchange upper_half_digit hU.1 fun k => measurable_indicator_continuous (hA k) (hF.mono (mem_v_all k))]
    _ = _ := integral_cong_ae_eq_on (volume_of_set_difference_is_zero sh hU h) fun x hx =>
        disjointed_indicator_sum_eq_value _ (h_n_ne_zero (by_contra fun hV => hx.2 ⟨hx.1, hV⟩))

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
