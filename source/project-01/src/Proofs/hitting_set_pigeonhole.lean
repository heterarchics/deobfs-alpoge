module
public import Proofs.resultant_separation_bounds

@[expose] public section

namespace bounded_height_framework_2.V.height_bound_roth_theorem
open Fintype (card)

private theorem sum_card_double_counting {α δ : Type} [Fintype α] [DecidableEq α]
    (S : Finset δ) (good : δ → Finset α) :
    ∑ d ∈ S, (good d).card = ∑ a : α, (S.filter fun d => a ∈ good d).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem pigeonhole_element_coverage {α δ : Type} [Fintype α] [Nonempty α]
    [DecidableEq α] (S : Finset δ) (good : δ → Finset α)
    (cone_satisfaction_2 : ∀ d ∈ S, card α ≤ 2 * (good d).card) :
    ∃ a : α, S.card ≤ 2 * (S.filter fun d => a ∈ good d).card := by
  by_contra! h
  have ideal_restriction_norm_bound : S.card * card α ≤ 2 * ∑ d ∈ S, (good d).card := by
    rw [Finset.mul_sum]
    simpa using Finset.card_nsmul_le_sum S (fun d => 2 * (good d).card) (card α) cone_satisfaction_2
  have h_pow_bound_10 : 2 * ∑ a : α, (S.filter fun d => a ∈ good d).card < card α * S.card := by
    rw [Finset.mul_sum]
    calc ∑ a : α, 2 * (S.filter fun d => a ∈ good d).card < ∑ _a : α, S.card :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => h a
      _ = card α * S.card := by simp [Finset.card_univ]
  rw [sum_card_double_counting] at ideal_restriction_norm_bound
  rw [Nat.mul_comm] at ideal_restriction_norm_bound
  exact absurd h_pow_bound_10 (not_lt.mpr ideal_restriction_norm_bound)

theorem hitting_set_bound_main : hitting_set_bound := by
  intro α δ _ _ N
  induction N with
  | zero =>
    intro S good hS _
    refine ⟨∅, by simp, fun d hd => ?_⟩
    have : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
    simp [this] at hd
  | succ N ih =>
    intro S good hS cone_satisfaction_2
    classical
    obtain ⟨a, ha⟩ := pigeonhole_element_coverage S good cone_satisfaction_2
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun d => a ∈ good d)
    have h_card_lt_pow : (S.filter fun d => a ∉ good d).card < 2 ^ N := by
      rw [pow_succ] at hS
      omega
    obtain ⟨𝓕, h_fiber_prop_2, h𝓕⟩ := ih _ good h_card_lt_pow
      fun d hd => cone_satisfaction_2 d (Finset.filter_subset _ _ hd)
    refine ⟨insert a 𝓕, (Finset.card_insert_le a 𝓕).trans (by omega), fun d hd => ?_⟩
    by_cases matrix_det_norm_lower_bound : a ∈ good d
    · exact ⟨a, Finset.mem_insert_self a 𝓕, matrix_det_norm_lower_bound⟩
    · obtain ⟨b, hb, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := h𝓕 d (Finset.mem_filter.mpr ⟨hd, matrix_det_norm_lower_bound⟩)
      exact ⟨b, Finset.mem_insert_of_mem hb, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩

end bounded_height_framework_2.V.height_bound_roth_theorem
