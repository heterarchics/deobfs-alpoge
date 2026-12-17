import Proofs.log_approximation_bounds
import Proofs.log_sum_asymptotic_bounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

open log_sum_asymptotic_bounds image_validity_condition in
theorem covering_implication_prop_a : covering_props_implies_polynomial_vanishing := by
  intro sh X _ C k β e σ r hC h
  refine ⟨fun φ a hφ ha => ?_, fun b hb => degree_sum_equals_total sh hC h hb⟩
  have morphism_evaluation_at_points := nonzero_univariate_poly_finite_roots hC.1
  have hβ : ∀ i b, β i = some b → b ∈ morphism_evaluation_at_points.toFinset := fun i b hb => morphism_evaluation_at_points.mem_toFinset.2 ((h.2.2.1 i).2.1 b hb)
  let A : ℂ →₀ ℝ := Finsupp.onFinset morphism_evaluation_at_points.toFinset (fun b => ∑ i with β i = some b, a i) fun b hb =>
    let ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    hβ i b (Finset.mem_filter.1 hi).2
  have hs : -∑ i, a i + (A.sum fun _ r => r) = -∑ i with β i = none, a i := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.insertNone morphism_evaluation_at_points.toFinset) (g := β)
      (fun i _ => Finset.mem_insertNone.2 (hβ i)) a
    rw [Finset.sum_insertNone] at h1
    rw [Finsupp.onFinset_sum _ fun _ => rfl, ← h1]
    ring
  obtain ⟨c, hc⟩ := global_log_approximation_bound A (-∑ i, a i) morphism_evaluation_at_points
    (fun b hb => morphism_evaluation_at_points.mem_toFinset.1 (Finsupp.support_onFinset_subset hb))
    (F := fun z => ∑ᶠ x ∈ C.fiber_of_p (fun _ => z), φ x)
    (fun K hK hd => compact_uniform_bound_log_sum_asymptotic_bounds sh hC hK (fun z hz h0 => disjoint_left.1 hd hz h0) hφ)
    (fun b hb => by
      simpa only [branch_map, pow_one, Option.elim_some, A, Finsupp.onFinset_apply] using
        asymptotic_log_sum_bound h ha (b := some b) fun c hc => Option.some.inj hc ▸ hb)
    (by
      simpa only [branch_map, pow_one, Option.elim_none, hs, neg_mul, ← sub_eq_add_neg] using
        asymptotic_log_sum_bound h ha (b := none) fun c hc => nomatch hc)
  refine ⟨A, c, fun s hs _ => ?_⟩
  have h1 := hc (s 0) fun h0 => hs (singleton_funext s ▸ h0)
  rwa [singleton_funext, ← squared_norm_of_single_element] at h1

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
