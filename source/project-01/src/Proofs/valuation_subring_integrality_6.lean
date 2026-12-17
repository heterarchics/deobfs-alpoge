import Proofs.transcendence_conditions

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.valuation_comap_integrality
open IntermediateField Set
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J (wronskian_2x2)
theorem adjoin_normalization_by_unit {k K ι : Type} [Field k] [Field K] [Algebra k K] {x : ι → K} (h : adjoin k (range x) = ⊤) (o : 1 ∈ range x) {b : ι} (n : x b ≠ 0) :
    adjoin k (range fun l => x l / x b) = ⊤ := by
  obtain ⟨c, e⟩ := o
  refine top_unique (h.ge.trans (adjoin_le_iff.2 ?_))
  rintro _ ⟨l, rfl⟩
  have : x l / x b / (x c / x b) ∈ _ := (adjoin k (range fun l => x l / x b)).div_mem (subset_adjoin k _ ⟨l, rfl⟩) (subset_adjoin k _ ⟨c, rfl⟩)
  rwa [e, div_div_div_cancel_right₀ n, div_one] at this
theorem ratio_in_adjoin_field {K : Type} [Field K] (O : ValuationSubring K) (g : K) {c : K} (n : c ≠ 0) : g / c ∈ O ↔ O.valuation g ≤ O.valuation c := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 n)]
theorem sum_measurable (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (jac : transcendence_main_conjectures.projection_finite_fiber_property) (valuation_integrality_from_three_hypotheses : transcendence_main_conjectures.valuation_integrality_from_jacobian) (flat_subproperty_from_valuation_separation : transcendence_main_conjectures.valuation_separation_property_transcendence_main_conjectures) (main_result_29 : transcendence_main_conjectures.valuation_discriminant_nonzero_bound) : transcendence_main_conjectures.automorphism_preserves_coefficients := by
  intro k K _ _ _ _ fg σ _ _ z D G_composition ι _ x top ac o sum_is_type_fn
  have t := fun b => adjoin_normalization_by_unit top o (sum_is_type_fn b).1
  have j := fun b => jac k K fg σ z D G_composition ι _ (t b) ac (sum_is_type_fn b).2
  refine ⟨fun O b ⟨_, h, u, i, adjugate_times_eval, hu⟩ => ?_, fun m g h => derivation_approximation_framework.pred_intersection_iff.2 fun O height_data_distance => ?_⟩
  · obtain ⟨J, Δ, unit_valuation_one_implies_isometry, v, tb⟩ := j b O (valuation_extension_property_instance k K fg σ O u i adjugate_times_eval).1.2 h
    exact ⟨J, valuation_integrality_from_three_hypotheses k K fg σ z D G_composition ι _ (t b) J Δ O u i unit_valuation_one_implies_isometry tb h v adjugate_times_eval hu⟩
  haveI : Nonempty ι := ⟨o.choose⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => O.valuation (x l)
  have mem : ∀ l, x l / x b ∈ O := fun l => (ratio_in_adjoin_field O _ (sum_is_type_fn b).1).2 (hb l)
  obtain ⟨J, Δ, unit_valuation_one_implies_isometry, v, tb⟩ := j b O height_data_distance.2 mem
  have n := pow_ne_zero m ((main_result_6_2 k K fg σ _ tb).2 z D G_composition).1
  refine ⟨_, fun a => mem (J a), ?_⟩
  rw [one_mul, ← map_pow]
  refine (ratio_in_adjoin_field O g n).1 (by_contra fun q => ?_)
  obtain ⟨O', u, i, adjugate_times_eval, hu, m', v', q'⟩ := flat_subproperty_from_valuation_separation k K fg σ z D G_composition ι _ (t b) Δ unit_valuation_one_implies_isometry.1 _ ⟨O, height_data_distance.2, mem, v, q⟩
  have := ((main_result_29 k K fg σ z D G_composition O' _ (valuation_extension_property_instance k K fg σ O' u i adjugate_times_eval).1.2 (valuation_integrality_from_three_hypotheses k K fg σ z D G_composition ι _ (t b) J Δ O' u i unit_valuation_one_implies_isometry tb m' v' adjugate_times_eval hu)).2.1 m g 1).1
    (h O' b ⟨(sum_is_type_fn b).1, m', u, i, adjugate_times_eval, hu⟩)
  rw [one_mul, ← map_pow] at this
  exact q' ((ratio_in_adjoin_field O' g n).2 this)
end transcendence_main_conjectures.valuation_comap_integrality
