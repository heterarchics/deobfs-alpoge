module

public import Proofs.ultrafilter_limit_entropy
public import Proofs.entropy_partition_subadditivity
import Proofs.scheme_evaluation_construction

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {F : Flat} {I : Finset Nat_index_type} {E : Finset ℝ}

section context
open embedding_scheme_construction
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
private theorem valid_closed_under_join {Q : path_x Nat_index_type → Prop} {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} (hs : s.is_basis_x Q)
    (hs' : s'.is_basis_x Q) : (s.eval_finset_sum_valuation_height_bounds_5 s').is_basis_x Q := by
  refine ⟨Sum.rec hs.1 hs'.1, Sum.rec (fun r => ?_) fun r => ?_⟩
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [zeta_function_structure.eval_finset_sum_valuation_height_bounds_5, zeta_function_structure.transport_object, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [zeta_function_structure.eval_finset_sum_valuation_height_bounds_5, zeta_function_structure.transport_object, hi]⟩

private theorem positivity_implies_indexed_norm_entropy_fiber (hE : ∀ a ∈ E, 0 < a) : modular_action_structure I E path_x.zero_2 :=
  ⟨⟨⟨∅, nonzero_eval_subtype.is_mono⟩, fun t ht => by rw [nonzero_eval_subtype.step_function_index_renaming_agreement, ite_eq_left ht]⟩,
    nonzero_eval_subtype.congruence_mono_index_renaming_agreement nonzero_eval_subtype.is_mono (empty_subset _), hE, fun s t hs hst _ => by
      rw [nonzero_eval_subtype.step_function_index_renaming_agreement, nonzero_eval_subtype.step_function_index_renaming_agreement, ite_eq_right hs.not_ge, ite_eq_right (hs.trans_le hst).not_ge]⟩

private theorem add_zero_identity_indexed_norm_entropy_fiber_3 (x : path_x Nat_index_type) : x.add path_x.zero_2 = x := funext fun t => by
  rw [path_x.add, nonzero_eval_subtype.step_function_index_renaming_agreement]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]

private theorem approximation_data_indexed_norm_entropy_fiber.double_sequence_convergence (Φ : approximation_data_indexed_norm_entropy_fiber F I E) (p : ℕ × ℕ) : g_function_property (Φ.Φ p) p.2 p.1 := fun S hS =>
  have : Nonempty S := ⟨⟨_, hS⟩⟩
  (Φ.E_g_eq_algebraMap p S).trans (F.f_g_eq _)

private theorem approximation_data_indexed_norm_entropy_fiber.tendsto_difference_zero_disjoint {I₁ I₂ : Finset Nat_index_type} (hd : Disjoint I₁ I₂) (Φ : approximation_data_indexed_norm_entropy_fiber F (I₁ ∪ I₂) E)
    {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} (hs : s.is_basis_x (modular_action_structure (I₁ ∪ I₂) E)) (hs' : s'.is_basis_x (modular_action_structure (I₁ ∪ I₂) E))
    (h : s.is_pull_family I₁) {x' x'' : path_x Nat_index_type} (hx' : modular_action_structure (I₁ ∪ I₂) E x') (h' : x'.is_valid_path I₂)
    (hx'' : modular_action_structure (I₁ ∪ I₂) E x'') (h'' : x''.is_valid_path I₂) :
    Tendsto (fun p : ℕ × ℕ => entropy_like_expression_def (Φ.Φ p) ((s.map_tuples fun x => x.add x').eval_finset_sum_valuation_height_bounds_5 s') (I₁ ∪ I₂) p.2 p.1 -
      entropy_like_expression_def (Φ.Φ p) ((s.map_tuples fun x => x.add x'').eval_finset_sum_valuation_height_bounds_5 s') (I₁ ∪ I₂) p.2 p.1) seq_elem (𝓝 0) := by
  rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hρ | hρ
  · simp only [entropy_like_expression_def, Fintype.card_eq_zero, Nat.cast_zero, zero_mul, sub_zero, tendsto_const_nhds]
  obtain ⟨K₁, K₁', h₁⟩ := combined_error_estimate (ρ := ρ) hd hs.1 hx' h h'
  obtain ⟨K₂, K₂', h₂⟩ := combined_error_estimate (ρ := ρ) hd hs.1 hx'' h h''
  have h_sum_bound_2 := ((c0_tendsto_zero K₁ K₁').add (c0_tendsto_zero K₂ K₂')).const_mul (Fintype.card (ρ ⊕ ρ') : ℝ)
  rw [add_zero, mul_zero] at h_sum_bound_2
  refine squeeze_zero_norm' ((eventually_positive_second_component (#(I₁ ∪ I₂) + 1)).mono fun p ⟨hL, hj⟩ => ?_) h_sum_bound_2
  have hj' : #(I₁ ∪ I₂) ≤ p.2 := by omega
  have kernel_nonzero : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (scheme_auxiliary_construction s' (I₁ ∪ I₂) E p.2).c u ≠ 0 := by
    obtain ⟨r | r⟩ := hρ
    · obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp [hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr ⟨(r, i, (evaluation_continuity_factorization.nonempty_when_card_le_j hj').some), by simp [scheme_auxiliary_construction, hi]⟩
  have e₁ := h₁ p.2 p.1 (scheme_nonvanishing_construction (Φ.Φ p) s.v s' _ p.2 kernel_nonzero) s.β hj (by exact_mod_cast hL) (Φ.double_sequence_convergence p)
  have e₂ := h₂ p.2 p.1 (scheme_nonvanishing_construction (Φ.Φ p) s.v s' _ p.2 kernel_nonzero) s.β hj (by exact_mod_cast hL) (Φ.double_sequence_convergence p)
  rw [entropy_like_expression_def, entropy_like_expression_def, ← mul_sub, sub_sub_sub_cancel_right, Real.norm_eq_abs, abs_mul, Nat.abs_cast,
    scheme_evaluation_compatibility _ (s.map_tuples _) s' hj' kernel_nonzero, scheme_evaluation_compatibility _ (s.map_tuples _) s' hj' kernel_nonzero]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le ..).trans (add_le_add e₁ ((abs_sub_comm ..).trans_le e₂)))
    (Nat.cast_nonneg _)

end context

theorem approximation_data_indexed_norm_entropy_fiber.q_satisfies_indexed_norm_entropy_fiber_2 (Φ : approximation_data_indexed_norm_entropy_fiber F I E) : invariance_under_adding_variable I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h hx' h' hd h₁ h₂
  obtain ⟨I', hI', hd', rfl⟩ : ∃ I', I₁ ⊆ I' ∧ Disjoint I' I₂ ∧ I' ∪ I₂ = I :=
    ⟨I \ I₂, subset_sdiff.2 ⟨h₁, hd⟩, sdiff_disjoint, sdiff_union_of_subset h₂⟩
  have h0 := Φ.tendsto_difference_zero_disjoint hd' hs hs' (fun i => nonzero_eval_subtype.congruence_mono_index_renaming_agreement (h i) hI') hx' h' (positivity_implies_indexed_norm_entropy_fiber hx'.2.2.1)
    (nonzero_eval_subtype.congruence_mono_index_renaming_agreement nonzero_eval_subtype.is_mono (empty_subset _))
  have house_zero_eq_zero_house_function_and_theta_polynomials : (s.map_tuples fun x => x.add path_x.zero_2) = s := by simp only [add_zero_identity_indexed_norm_entropy_fiber_3, zeta_function_structure.map_tuples]
  have boolean_component_weight : (s.map_tuples fun x => x.add x').is_basis_x (modular_action_structure (I' ∪ I₂) E) := ⟨fun i => renaming_preserves_addition (hs.1 i) hx', hs.2⟩
  rw [house_zero_eq_zero_house_function_and_theta_polynomials] at h0
  exact sub_eq_zero.1 (tendsto_nhds_unique ((Φ.limit_tendsto (valid_closed_under_join boolean_component_weight hs')).sub (Φ.limit_tendsto (valid_closed_under_join hs hs')))
    (h0.mono_left (Ultrafilter.of_le _)))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
