module

public import Proofs.approximation_limit_structure
import Proofs.matrix_height_invariance
import Proofs.height_pairing_valuation

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open height_pairing_valuation_bounds embedding_scheme_construction
variable {F : Flat} {I : Finset Nat_index_type} {E : Finset ℝ}

theorem modular_action_structure.move {x : path_x Nat_index_type} (hx : modular_action_structure I E x) {g : Equiv.Perm (coordinate_function_space Nat_index_type)}
    (hg : Renaming g I) :
    modular_action_structure I E (x.move g) :=
  renaming_preserves_validity hx hg

section aux
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

private theorem cost_bound_under_renaming {φ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)} {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'} {j : ℕ}
    {L c : ℝ} (hc : Fintype.card ρ' = Fintype.card ρ)
    (h : Nonempty ρ → local_height_pairing φ s' I j ≤ local_height_pairing φ s I j + c) :
    entropy_like_expression_def φ s' I j L ≤ entropy_like_expression_def φ s I j L + Fintype.card ρ * c := by
  unfold entropy_like_expression_def
  rw [hc, ← mul_add]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · have := h hρ
    dsimp only [local_height_pairing] at this
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

private theorem total_cost_invariant_under_renaming {φ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)} {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'} {j : ℕ}
    {L : ℝ} (hc : Fintype.card ρ' = Fintype.card ρ)
    (h : Nonempty ρ → local_height_pairing φ s' I j = local_height_pairing φ s I j) :
    entropy_like_expression_def φ s' I j L = entropy_like_expression_def φ s I j L := by
  unfold entropy_like_expression_def
  rw [hc]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · congr 2
    exact h hρ

private theorem per_step_cost_formula [Nonempty ρ] (φ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (s : zeta_measure_structure Nat_index_type ρ κ) (j : ℕ) (L : ℝ) :
    local_height_pairing φ s I j =
    entropy_like_expression_def φ s I j L / Fintype.card ρ + L * (Real.log (Fintype.card ρ) + transfer_structure_linear_algebra_transfer I j) := by
  rw [entropy_like_expression_def, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  ring

variable [DecidableEq ρ] [DecidableEq ρ'] (Φ : approximation_structure_indexed_norm_entropy_fiber F I E)

private theorem approximation_structure_indexed_norm_entropy_fiber.phi_zero_on_empty_type [IsEmpty ρ] {s : zeta_measure_structure Nat_index_type ρ κ} (hs : s.is_basis_x (modular_action_structure I E)) :
    Φ.q s = 0 :=
  tendsto_eq_of_eventually_eq (Φ.approximation_tendsto hs) tendsto_const_nhds (.of_forall fun _ => by simp [entropy_like_expression_def])

private theorem approximation_structure_indexed_norm_entropy_fiber.phi_additive_on_combination {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'}
    (hs : s.is_basis_x (modular_action_structure I E)) (hs' : s'.is_basis_x (modular_action_structure I E)) (h : IsEmpty ρ ∨ IsEmpty ρ') :
    Φ.q (s.height_sum_le_bounded_arithmetic_instances_3 s') = Φ.q s + Φ.q s' := by
  have hss := add_preserves_property_q hs hs'
  rcases h with hρ | hρ
  · have boolean_component_weight : s.v = 0 := Subsingleton.elim _ _
    rw [Φ.phi_zero_on_empty_type hs, zero_add]
    refine tendsto_eq_of_eventually_eq (Φ.approximation_tendsto hss) (Φ.approximation_tendsto hs') ?_
    filter_upwards [eventually_pos_and_large #I] with p hp
    refine total_cost_invariant_under_renaming (by simp [Fintype.card_sum]) fun hn => ?_
    rw [← second_component_invariant _ s (implies_nonzero_height_pairing_valuation_bounds_3 hs') hp.2, ← boolean_component_weight]
    rfl
  · have boolean_component_weight : s'.v = 0 := Subsingleton.elim _ _
    rw [Φ.phi_zero_on_empty_type hs', add_zero]
    refine tendsto_eq_of_eventually_eq (Φ.approximation_tendsto hss) (Φ.approximation_tendsto hs) ?_
    filter_upwards [eventually_pos_and_large #I] with p hp
    refine total_cost_invariant_under_renaming (by simp [Fintype.card_sum]) fun hn => ?_
    rw [← first_component_invariant _ s' (implies_nonzero_height_pairing_valuation_bounds_3 hs) hp.2, ← boolean_component_weight]
    rfl

end aux

namespace approximation_structure_indexed_norm_entropy_fiber
variable (Φ : approximation_structure_indexed_norm_entropy_fiber F I E)

theorem integral_monotone_bound : matrix_reduction_property I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' p p' q hs hs' hpp hpp' boolean_component_weight hq
  beta_reduce
  have hc := Matrix.square_of_invertible p p' hpp hpp'
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have := Fintype.card_eq_zero_iff.1 (hc.trans Fintype.card_eq_zero)
    rw [Φ.phi_zero_on_empty_type hs', Φ.phi_zero_on_empty_type hs]
  have : Nonempty ρ' := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  obtain ⟨K₀, hK₀⟩ := g_on_edge_set_bounded_linearly Φ (positive_exponents_under_Q hs)
  refine tendsto_ineq_with_error_terms (Φ.approximation_tendsto hs') (Φ.approximation_tendsto hs)
    (Fintype.card ρ * (Real.log (Fintype.card κ') * K₀)) 0 ?_
  filter_upwards [eventually_pos_and_large #I] with n hp
  have := cost_bound_under_renaming (L := n.1) hc fun _ =>
    height_bound_under_matrix_transform_height_pairing_valuation_bounds_3 (Φ.Φ n) p q boolean_component_weight hq (implies_nonzero_height_pairing_valuation_bounds_3 hs) (implies_nonzero_height_pairing_valuation_bounds_3 hs') hp.2
  rw [zero_div, add_zero]
  nlinarith [hK₀ n,
    mul_nonneg (Nat.cast_nonneg (Fintype.card ρ)) (Real.log_natCast_nonneg (Fintype.card κ'))]

theorem composition_inequality_property : composition_inequality I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s u s' hs hs' hb
  refine tendsto_ineq_with_error_terms (Φ.approximation_tendsto (add_preserves_property_q hs hs')) (Φ.approximation_tendsto hb) 0 0 ?_
  filter_upwards [eventually_pos_and_large #I] with p hp
  have := cost_bound_under_renaming (c := 0) (L := p.1) rfl fun _ =>
    (join_le_extend (Φ.Φ p) s u s' (implies_nonzero_height_pairing_valuation_bounds_3 (add_preserves_property_q hs hs')) hp.2).trans_eq (add_zero _).symm
  rw [zero_div]
  linarith

theorem renaming_invariance_of_f_property : renaming_invariance_of_f I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' g hs hs' hg
  have hm : (s.map_tuples (path_x.move g)).is_basis_x (modular_action_structure I E) := ⟨fun i => (hs.1 i).move hg, hs.2⟩
  refine tendsto_eq_of_eventually_eq (Φ.approximation_tendsto (add_preserves_property_q hm hs')) (Φ.approximation_tendsto (add_preserves_property_q hs hs')) ?_
  filter_upwards [eventually_pos_and_large #I] with p hp
  refine total_cost_invariant_under_renaming rfl fun hn => height_invariant_under_renamed_pair _ s s' hg ?_ hp.2
  rcases nonempty_sum.1 hn with h | h
  exacts [.inl (implies_nonzero_height_pairing_valuation_bounds_3 hs), .inr (implies_nonzero_height_pairing_valuation_bounds_3 hs')]

theorem f_subadditivity_property : f_subadditivity I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' hs hs'
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact (Φ.phi_additive_on_combination hs hs' (.inl hρ)).le
  rcases isEmpty_or_nonempty ρ' with h_one_le_rho_2 | h_one_le_rho_2
  · exact (Φ.phi_additive_on_combination hs hs' (.inr h_one_le_rho_2)).le
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨K', hK'⟩ := Φ.bdd s' hs'
  obtain ⟨C, hC⟩ := G_bounded_by_first_coord_plus_linear Φ (positive_exponents_under_Q hs)
  have hb : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have hb' : (1 : ℝ) ≤ Fintype.card ρ' := Nat.one_le_cast.2 Fintype.card_pos
  have hB := Real.mul_log_nonneg (show (1 : ℝ) ≤ Fintype.card ρ + Fintype.card ρ' by linarith)
  refine tendsto_ineq_with_error_terms (Φ.approximation_tendsto (add_preserves_property_q hs hs'))
    ((Φ.approximation_tendsto hs).add (Φ.approximation_tendsto hs'))
    (((Fintype.card ρ : ℝ) + Fintype.card ρ') *
      Real.log ((Fintype.card ρ : ℝ) + Fintype.card ρ') * C) (2 * max K K' ^ 2) ?_
  filter_upwards [eventually_pos_and_large #I, hK, hK', fst_tendsto_atTop.eventually_ge_atTop (max K K')]
    with p hp ht ht' hM
  have hL : (0 : ℝ) < p.1 := Nat.cast_pos.2 hp.1
  obtain ⟨gamma_reduced_eq, galois_equivariance⟩ := hC p hp.1
  have exp_nilpotent_intertiner :=
    exp_subadditivity_join (Φ.Φ p) (implies_nonzero_height_pairing_valuation_bounds_3 hs) (implies_nonzero_height_pairing_valuation_bounds_3 hs') hp.2 (hL.trans_le gamma_reduced_eq)
  rw [per_step_cost_formula _ s _ p.1, per_step_cost_formula _ s' _ p.1] at exp_nilpotent_intertiner
  have key := exp_sum_lower_bound hL gamma_reduced_eq hM hb hb' (ht.trans (le_max_left _ _))
    (ht'.trans (le_max_right _ _)) exp_nilpotent_intertiner
  dsimp only [local_height_pairing] at key
  rw [entropy_like_expression_def, Fintype.card_sum, Nat.cast_add]
  linarith [mul_nonneg hB (sub_nonneg.2 galois_equivariance)]

theorem doubling_self_join_property : doubling_self_join I E Φ.q := by
  intro ρ κ _ _ _ s hs
  beta_reduce
  refine le_antisymm ((Φ.f_subadditivity_property s s hs hs).trans_eq (two_mul _).symm) ?_
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Φ.phi_additive_on_combination hs hs (.inl hρ), two_mul]
  obtain ⟨C, hC⟩ := G_bounded_by_first_coord_plus_linear Φ (positive_exponents_under_Q hs)
  refine tendsto_ineq_with_error_terms ((Φ.approximation_tendsto hs).const_mul 2) (Φ.approximation_tendsto (add_preserves_property_q hs hs)) 0 0 ?_
  filter_upwards [eventually_pos_and_large #I] with p hp
  have hd := selfjoin_adds_log_two (Φ.Φ p) (implies_nonzero_height_pairing_valuation_bounds_3 hs) hp.2
  rw [g_equals_G_on_univ Φ hp.1] at hd
  dsimp only [local_height_pairing] at hd
  rw [entropy_like_expression_def, entropy_like_expression_def, Fintype.card_sum, hd, zero_div, zero_mul, add_zero, add_zero, Nat.cast_add,
    ← two_mul, Real.log_mul two_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  nlinarith [(hC p hp.1).1,
    mul_nonneg (Nat.cast_nonneg (Fintype.card ρ)) (Real.log_nonneg one_le_two)]

theorem level_preservation_under_scaling {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (h : ∀ p : ℕ × ℕ, 0 < p.1 → ∀ {X : bool_or_finset_sum E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ),
      T ≠ 0 → (Φ.Φ p).val ((ℓ : ℚ) • T) = (Φ.Φ p).val T - 1) : level_preservation_property I E Φ.q ℓ := by
  intro ρ κ _ _ _ _ s i hs hs'
  refine tendsto_eq_of_eventually_eq (Φ.approximation_tendsto hs') (Φ.approximation_tendsto hs) ?_
  filter_upwards [eventually_pos_and_large #I] with p hp
  refine total_cost_invariant_under_renaming rfl fun _ => height_invariant_under_scaling _ s i ℓ (by exact_mod_cast hℓ) (fun T hT => ?_)
    (implies_nonzero_height_pairing_valuation_bounds_3 hs) (implies_nonzero_height_pairing_valuation_bounds_3 hs') hp.2
  rw [Int.cast_natCast]
  exact h p hp.1 T hT

end approximation_structure_indexed_norm_entropy_fiber
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
