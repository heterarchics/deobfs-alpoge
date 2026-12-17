module
public import Proofs.mean_log_abs_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.height_bound_norm_decomposition
open NumberField Module TopologicalSpace proper_integral_group_object_etale_derivations_galois_spectrum

private theorem finite_support_sum_decomposition_height_bound_norm_decomposition {α : Type*} {l n : α → ℝ} (hl : l.support.Finite)
    (hn : ∀ w, 0 ≤ n w) (p q : α → Prop) (hpq : ∀ w, q w ↔ ¬ p w) :
    ∃ T₁ T : Finset α, (∀ w ∈ T₁, p w) ∧
      ∑ᶠ w, l w - ∑ᶠ (w : α) (_ : q w), min (l w) (n w) ≤
        ∑ w ∈ T, (l w - n w) + ∑ w ∈ T₁, n w := by
  classical
  set s := hl.toFinset with hs
  refine ⟨s.filter p, s.filter (fun w => p w ∨ n w < l w),
    fun w hw => (Finset.mem_filter.1 hw).2, ?_⟩
  have h₁ : ∑ᶠ w, l w = ∑ w ∈ s, l w :=
    finsum_eq_sum_of_support_subset l hl.coe_toFinset.superset
  have h₂ : ∑ᶠ (w : α) (_ : q w), min (l w) (n w) =
      ∑ w ∈ s, if q w then min (l w) (n w) else 0 := by
    rw [← finsum_eq_sum_of_support_subset]
    · exact finsum_congr fun w => finsum_eq_if
    · intro w hw
      rw [hs, Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0
      apply hw
      simp [h0, min_eq_left (hn w)]
  rw [h₁, h₂, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hp : p w
  · have hq : ¬ q w := fun h => (hpq w).1 h hp
    simp only [hp, hq, true_or, ite_true, ite_false]
    linarith
  · have hq : q w := (hpq w).2 hp
    by_cases hlt : n w < l w
    · simp only [hp, hq, hlt, or_true, ite_true, ite_false, min_eq_right hlt.le]
      linarith
    · simp only [hp, hq, hlt, or_false, ite_true, ite_false, min_eq_left (not_lt.1 hlt)]
      linarith

theorem opaque_implication_chain_height_bound_norm_decomposition (hW : support_finiteness_on_divisor_complement) (hU : proper_closed_generic_point_regularity) (hS : place_restriction_ramification)
    (h : height_bound_with_degree_valuation_wronskian_derivation_main_2) : height_bound_pair_of_divisors_valuation_wronskian_derivation_main_2 := by
  intro k _ _ V K D A hK hD hA r ε hε
  obtain ⟨Z₀, zero_set_exists, H⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) r ε hε
  obtain ⟨Z, morphism_evaluation_at_points, h_subvariety_prop, analytic_const_impl⟩ := exists_closed_subvariety_containing_divisor hU D Z₀ zero_set_exists
  refine ⟨Z, morphism_evaluation_at_points, fun S def_index_map discr_log_bound_height_bound_monomial_system lambda_slope h_main_goal h_log_d_le_e inverse_in_a_prime => ?_⟩
  obtain ⟨C₀, hC₀⟩ := H def_index_map lambda_slope (fun _ => discr_log_bound_height_bound_monomial_system) h_main_goal inverse_in_a_prime (fun _ => h_log_d_le_e)
  obtain ⟨C, hC⟩ := hS k S
  refine ⟨C₀ + max C 0, fun F _ _ _ hr P hP => ?_⟩
  have hfin := hW k V D discr_log_bound_height_bound_monomial_system h_log_d_le_e F P fun hx => hP (analytic_const_impl hx)
  obtain ⟨T₁, T, hT₁, hle⟩ :=
    finite_support_sum_decomposition_height_bound_norm_decomposition (n := fun w : theory_with_continuous_lub F => w.place_weight_place_norm_weight_bound) hfin mean_log_abs_norm_nonneg
      (fun w => ∃ v ∈ S, w.place_compatible v) (fun w => ∀ v ∈ S, ¬ w.place_compatible v) fun w => by simp
  have hT := hC₀ F hr P (fun hx => hP (h_subvariety_prop hx)) T fun _ => 0
  simp only [Finset.sum_coe_sort T (fun w => discr_log_bound_height_bound_monomial_system F P w - w.place_weight_place_norm_weight_bound)] at hT
  have h_c_applied := hC F T₁ hT₁
  have hd : (0 : ℝ) ≤ finrank k F := Nat.cast_nonneg _
  have hsub := div_le_div_of_nonneg_right hle hd
  rw [sub_div, add_div] at hsub
  have finite_place_avg_bound : (∑ w ∈ T₁, w.place_weight_place_norm_weight_bound) / finrank k F ≤ max C 0 :=
    div_le_of_le_mul₀ hd (le_max_right _ _)
      (h_c_applied.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd))
  change def_index_map.normalized_sum_all_places P + (∑ᶠ w, discr_log_bound_height_bound_monomial_system F P w) / finrank k F ≤
    (∑ᶠ (w : theory_with_continuous_lub F) (_ : ∀ v ∈ S, ¬ w.place_compatible v), min (discr_log_bound_height_bound_monomial_system F P w) w.place_weight_place_norm_weight_bound) / finrank k F +
      discriminant_ratio_log k F + ε * lambda_slope.normalized_sum_all_places P + (C₀ + max C 0)
  linarith

end bounded_height_framework.distance_completeness.height_bound_norm_decomposition
