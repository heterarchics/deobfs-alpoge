module

public import Proofs.ultrafilter_limit_entropy
import Proofs.height_pairing_valuation
import Proofs.height_pairing_limits

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open height_pairing_valuation_bounds embedding_scheme_construction
variable {F : Flat} {I : Finset Nat_index_type} {E : Finset ℝ}

theorem modular_action_structure.move {x : path_x Nat_index_type} (hx : modular_action_structure I E x) {g : Equiv.Perm (coordinate_function_space Nat_index_type)} (hg : Renaming g I) :
    modular_action_structure I E (x.move g) := renaming_preserves_membership hx hg

section aux
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

private theorem entropy_bound_with_equal_cardinality {φ : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)} {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} {j : ℕ} {L c : ℝ}
    (hc : Fintype.card ρ' = Fintype.card ρ) (h : Nonempty ρ → local_height_pairing φ s' I j ≤ local_height_pairing φ s I j + c) :
    entropy_like_expression_def φ s' I j L ≤ entropy_like_expression_def φ s I j L + Fintype.card ρ * c := by
  rw [entropy_like_expression_def, entropy_like_expression_def, hc, ← mul_add]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact mul_le_mul_of_nonneg_left (by linarith [h hρ]) (Nat.cast_nonneg _)

private theorem entropy_equality_with_equal_cardinality {φ : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)} {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} {j : ℕ} {L : ℝ}
    (hc : Fintype.card ρ' = Fintype.card ρ) (h : Nonempty ρ → local_height_pairing φ s' I j = local_height_pairing φ s I j) :
    entropy_like_expression_def φ s' I j L = entropy_like_expression_def φ s I j L := by
  rw [entropy_like_expression_def, entropy_like_expression_def, hc]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact congrArg (fun a => _ * (a - _)) (h hρ)

private theorem entropy_decomposition_formula_indexed_norm_entropy_fiber [Nonempty ρ] (φ : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (s : zeta_function_structure Nat_index_type ρ κ) (j : ℕ) (L : ℝ) : local_height_pairing φ s I j =
    entropy_like_expression_def φ s I j L / Fintype.card ρ + L * (Real.log (Fintype.card ρ) + fiber_weighted_sum I j) := by
  rw [entropy_like_expression_def, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), sub_add_cancel]

variable [DecidableEq ρ] [DecidableEq ρ'] (Φ : approximation_data_indexed_norm_entropy_fiber F I E)

private theorem approximation_data_indexed_norm_entropy_fiber.q_zero_on_empty_index [IsEmpty ρ] {s : zeta_function_structure Nat_index_type ρ κ} (hs : s.valid_basis_conditions (modular_action_structure I E)) : Φ.q s = 0 :=
  limit_equality_eventually_eq (Φ.limit_tendsto hs) tendsto_const_nhds (.of_forall fun _ => by simp [entropy_like_expression_def])

private theorem approximation_data_indexed_norm_entropy_fiber.q_additive_on_empty_index {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} (hs : s.valid_basis_conditions (modular_action_structure I E))
    (hs' : s'.valid_basis_conditions (modular_action_structure I E)) (h : IsEmpty ρ ∨ IsEmpty ρ') : Φ.q (s.finsum_x s') = Φ.q s + Φ.q s' := by
  rcases h with h | h
  · rw [Φ.q_zero_on_empty_index hs, zero_add]
    refine limit_equality_eventually_eq (Φ.limit_tendsto (valid_closed_under_join hs hs')) (Φ.limit_tendsto hs')
      ((eventually_positive_second_component #I).mono fun p hp => entropy_equality_with_equal_cardinality (by simp) fun _ => ?_)
    rw [← phi_of_eq_phi_of_s_prime _ s (implies_nonzero_height_pairing_valuation_bounds_2 hs') hp.2, ← Subsingleton.elim s.v 0]
    rfl
  · rw [Φ.q_zero_on_empty_index hs', add_zero]
    refine limit_equality_eventually_eq (Φ.limit_tendsto (valid_closed_under_join hs hs')) (Φ.limit_tendsto hs)
      ((eventually_positive_second_component #I).mono fun p hp => entropy_equality_with_equal_cardinality (by simp) fun _ => ?_)
    rw [← height_pairing_invariant_under_block_combine _ s' (implies_nonzero_height_pairing_valuation_bounds_2 hs) hp.2, ← Subsingleton.elim s'.v 0]
    rfl

end aux

namespace approximation_data_indexed_norm_entropy_fiber
variable (Φ : approximation_data_indexed_norm_entropy_fiber F I E)

theorem q_monotone_under_isomorphism : monotone_under_isomorphism I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' p p' q hs hs' h h' boolean_component_weight hq
  have hc : Fintype.card ρ' = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rwa [h, h', Matrix.trace_one, Matrix.trace_one, Nat.cast_inj] at this
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have : IsEmpty ρ' := Fintype.card_eq_zero_iff.1 (hc.trans Fintype.card_eq_zero)
    exact ((Φ.q_zero_on_empty_index hs').trans (Φ.q_zero_on_empty_index hs).symm).le
  have : Nonempty ρ' := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  obtain ⟨K, hK⟩ := g_on_edge_set_bounded Φ (energy_components_positive hs)
  refine limit_inequality_with_error_bound (Φ.limit_tendsto hs') (Φ.limit_tendsto hs) (Fintype.card ρ * (Real.log (Fintype.card κ') * K)) 0
    ((eventually_positive_second_component #I).mono fun r hr => ?_)
  rw [zero_div, add_zero, mul_assoc, mul_assoc]
  refine entropy_bound_with_equal_cardinality hc fun _ => (height_bound_under_matrix_transform_height_pairing_valuation_bounds_2 _ p q boolean_component_weight hq (implies_nonzero_height_pairing_valuation_bounds_2 hs) (implies_nonzero_height_pairing_valuation_bounds_2 hs') hr.2).trans ?_
  linarith [mul_le_mul_of_nonneg_left (hK r) (Real.log_natCast_nonneg (Fintype.card κ'))]

theorem q_monotone_under_combination : monotone_under_combination I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s u s' hs hs' hu
  have hsum := valid_closed_under_join hs hs'
  refine le_of_tendsto_of_tendsto (Φ.limit_tendsto hsum) (Φ.limit_tendsto hu)
    (((eventually_positive_second_component #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  simpa using entropy_bound_with_equal_cardinality (c := 0) rfl fun _ =>
    (phi_leq_phi (Φ.Φ p) s u s' (implies_nonzero_height_pairing_valuation_bounds_2 hsum) hp.2).trans_eq (add_zero _).symm

theorem q_invariant_under_renaming : invariance_under_renaming I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' g hs hs' hg
  have hm : (s.map_tuples (path_x.move g)).valid_basis_conditions (modular_action_structure I E) := ⟨fun i => (hs.1 i).move hg, hs.2⟩
  refine limit_equality_eventually_eq (Φ.limit_tendsto (valid_closed_under_join hm hs')) (Φ.limit_tendsto (valid_closed_under_join hs hs'))
    ((eventually_positive_second_component #I).mono fun p hp => entropy_equality_with_equal_cardinality rfl fun hρ => renaming_preserves_pairing _ s s' hg ?_ hp.2)
  rcases nonempty_sum.1 hρ with _ | _
  exacts [.inl (implies_nonzero_height_pairing_valuation_bounds_2 hs), .inr (implies_nonzero_height_pairing_valuation_bounds_2 hs')]

theorem q_is_subadditive : subadditivity_indexed_norm_entropy_fiber_2 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' hs hs'
  by_cases hρ : IsEmpty ρ ∨ IsEmpty ρ'
  · exact (Φ.q_additive_on_empty_index hs hs' hρ).le
  obtain ⟨_, _⟩ : Nonempty ρ ∧ Nonempty ρ' := by simpa [not_or] using hρ
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨K', hK'⟩ := Φ.bdd s' hs'
  obtain ⟨C, hC⟩ := G_bounded_by_first_plus_error Φ (energy_components_positive hs)
  set B : ℝ := Fintype.card ρ + Fintype.card ρ'
  have hb : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have hb' : (1 : ℝ) ≤ Fintype.card ρ' := Nat.one_le_cast.2 Fintype.card_pos
  have hB : 0 ≤ B * Real.log B := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  refine limit_inequality_with_error_bound (Φ.limit_tendsto (valid_closed_under_join hs hs')) ((Φ.limit_tendsto hs).add (Φ.limit_tendsto hs'))
    (B * Real.log B * C) (2 * max K K' ^ 2) ?_
  filter_upwards [eventually_positive_second_component #I, hK, hK', filter_first_component_tendsto_atTop.eventually_ge_atTop (max K K')] with p hp h1 h2 hL
  have l_pos : (0 : ℝ) < p.1 := Nat.cast_pos.2 hp.1
  obtain ⟨hG, hG'⟩ := hC p hp.1
  have h := exp_height_subadditivity (Φ.Φ p) (implies_nonzero_height_pairing_valuation_bounds_2 hs) (implies_nonzero_height_pairing_valuation_bounds_2 hs') hp.2 (l_pos.trans_le hG)
  rw [entropy_decomposition_formula_indexed_norm_entropy_fiber _ s _ p.1, entropy_decomposition_formula_indexed_norm_entropy_fiber _ s' _ p.1] at h
  have h3 := combined_exp_inequality l_pos hG hL hb hb' (h1.trans (le_max_left ..)) (h2.trans (le_max_right ..)) h
  rw [entropy_like_expression_def, Fintype.card_sum, Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hG') hB]

theorem q_doubling_self_join : doubling_self_join I E Φ.q := by
  intro ρ κ _ _ _ s hs
  refine le_antisymm ((Φ.q_is_subadditive s s hs hs).trans_eq (two_mul _).symm) ?_
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ((Φ.q_additive_on_empty_index hs hs (.inl hρ)).trans (two_mul _).symm).ge
  obtain ⟨C, hC⟩ := G_bounded_by_first_plus_error Φ (energy_components_positive hs)
  refine le_of_tendsto_of_tendsto ((Φ.limit_tendsto hs).const_mul 2) (Φ.limit_tendsto (valid_closed_under_join hs hs))
    (((eventually_positive_second_component #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  have hb : (0 : ℝ) < Fintype.card ρ := Nat.cast_pos.2 Fintype.card_pos
  have h := phi_of_self_equals_phi_plus_log2 (Φ.Φ p) (implies_nonzero_height_pairing_valuation_bounds_2 hs) hp.2
  have h2 := mul_le_mul_of_nonneg_left (hC p hp.1).1 (mul_nonneg hb.le (Real.log_nonneg one_le_two))
  rw [local_height_pairing, local_height_pairing, g_univ_equals_G Φ hp.1] at h
  simp only [entropy_like_expression_def, h, Fintype.card_sum, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hb.ne']
  linarith

theorem q_scaling_invariance_under_column_op {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (h : ∀ p : ℕ × ℕ, 0 < p.1 → ∀ {X : bool_or_finset_sum E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      (Φ.Φ p).val ((ℓ : ℚ) • T) = (Φ.Φ p).val T - 1) : invariance_under_column_op I E Φ.q ℓ := by
  intro ρ κ _ _ _ _ s i hs hs'
  exact limit_equality_eventually_eq (Φ.limit_tendsto hs') (Φ.limit_tendsto hs) ((eventually_positive_second_component #I).mono fun p hp =>
    entropy_equality_with_equal_cardinality rfl fun _ => pairing_invariant_under_update _ s i ℓ (Nat.cast_ne_zero.2 hℓ) (h p hp.1) (implies_nonzero_height_pairing_valuation_bounds_2 hs)
      (implies_nonzero_height_pairing_valuation_bounds_2 hs') hp.2)

end approximation_data_indexed_norm_entropy_fiber
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
