module

public import Proofs.approximation_limit_structure
public import Proofs.entropy_partition_bounds
import Proofs.embedding_scheme_construction
import Proofs.height_pairing_valuation

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {F : Flat} {I : Finset Nat_index_type} {E : Finset ℝ}

section context
open embedding_scheme_construction
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ']

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
private theorem add_preserves_property_q {Q : path_x Nat_index_type → Prop} {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'}
    (hs : s.is_basis_x Q) (hs' : s'.is_basis_x Q) : (s.height_sum_le_bounded_arithmetic_instances_3 s').is_basis_x Q :=
  height_pairing_valuation_bounds.add_preserves_property_q hs hs'

private theorem all_positive_is_measurable_set (hE : ∀ a ∈ E, 0 < a) : modular_action_structure I E path_x.integrable_zero_2 :=
  ⟨⟨⟨∅, nonzero_eval_subtype.monotone_on_empty⟩, fun t ht => by simp [nonzero_eval_subtype.step_function_index_renaming_agreement, ht]⟩,
    nonzero_eval_subtype.agree_on_subset_monotone nonzero_eval_subtype.monotone_on_empty (empty_subset I), hE,
    fun s t hs hst _ => by simp [nonzero_eval_subtype.step_function_index_renaming_agreement, hs.not_ge, (hs.trans_le hst).not_ge]⟩

private theorem add_zero_eq_self (x : path_x Nat_index_type) : x.add path_x.integrable_zero_2 = x := by
  funext t
  by_cases ht : t ≤ 0 <;> simp [path_x.add, nonzero_eval_subtype.step_function_index_renaming_agreement, ht]

private theorem approximation_structure_indexed_norm_entropy_fiber.phi_pair_symmetric (Φ : approximation_structure_indexed_norm_entropy_fiber F I E) (p : ℕ × ℕ) : g_function_property (Φ.Φ p) p.2 p.1 := by
  intro S hS
  have : Nonempty S := ⟨⟨_, hS⟩⟩
  exact (Φ.E_g_eq_algebraMap p S).trans (F.flat_mean_sup_projection_equals_g _)

private theorem approximation_structure_indexed_norm_entropy_fiber.tendsto_shift_difference_zero {I₁ I₂ : Finset Nat_index_type} (hd : Disjoint I₁ I₂)
    (Φ : approximation_structure_indexed_norm_entropy_fiber F (I₁ ∪ I₂) E) {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'}
    (hs : s.is_basis_x (modular_action_structure (I₁ ∪ I₂) E)) (hs' : s'.is_basis_x (modular_action_structure (I₁ ∪ I₂) E))
    (h : s.is_pull_family I₁) {x' x'' : path_x Nat_index_type} (hx' : modular_action_structure (I₁ ∪ I₂) E x') (h' : x'.is_valid_path I₂)
    (hx'' : modular_action_structure (I₁ ∪ I₂) E x'') (h'' : x''.is_valid_path I₂) :
    Tendsto (fun p : ℕ × ℕ =>
      entropy_like_expression_def (Φ.Φ p) ((s.map_tuples fun x => x.add x').height_sum_le_bounded_arithmetic_instances_3 s') (I₁ ∪ I₂) p.2 p.1 -
      entropy_like_expression_def (Φ.Φ p) ((s.map_tuples fun x => x.add x'').height_sum_le_bounded_arithmetic_instances_3 s') (I₁ ∪ I₂) p.2 p.1)
      seq_elem (𝓝 0) := by
  rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hr | hr
  · exact tendsto_const_nhds.congr fun p => by simp [entropy_like_expression_def]
  have kernel_nonzero : ∀ j, #(I₁ ∪ I₂) ≤ j →
      (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (scheme_auxiliary_construction s' (I₁ ∪ I₂) E j).c u ≠ 0 := by
    intro j hj
    rcases hr with ⟨r | r⟩
    · obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp [hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr ⟨(r, i, (evaluation_continuity_factorization.omega_S_nonempty hj).some), by simp [scheme_auxiliary_construction, hi]⟩
  have key : ∀ {a a' b b' m X e e' : ℝ}, a = a' → b = b' → |a' - m| ≤ e → |b' - m| ≤ e' →
      ‖(Fintype.card (ρ ⊕ ρ') : ℝ) * (a - X) - Fintype.card (ρ ⊕ ρ') * (b - X)‖ ≤
        Fintype.card (ρ ⊕ ρ') * (e + e') := by
    rintro a _ b _ m X e e' rfl rfl h1 h2
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, Nat.abs_cast, sub_sub_sub_cancel_right]
    gcongr
    exact (abs_sub_le a m b).trans (add_le_add h1 (abs_sub_comm m b ▸ h2))
  obtain ⟨K₁, K₁', h₁⟩ := add_complexity_approximation_error (ρ := ρ) hd hs.1 hx' h h'
  obtain ⟨K₂, K₂', h₂⟩ := add_complexity_approximation_error (ρ := ρ) hd hs.1 hx'' h h''
  have hc := ((c0_tendsto_zero K₁ K₁').add (c0_tendsto_zero K₂ K₂')).const_mul
    (Fintype.card (ρ ⊕ ρ') : ℝ)
  rw [add_zero, mul_zero] at hc
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [eventually_pos_and_large (#(I₁ ∪ I₂) + 1)] with p ⟨hL, hj⟩
  have hj' : #(I₁ ∪ I₂) ≤ p.2 := by omega
  exact key (combined_eval _ (s.map_tuples fun x => x.add x') s' hj' (kernel_nonzero _ hj'))
    (combined_eval _ (s.map_tuples fun x => x.add x'') s' hj' (kernel_nonzero _ hj'))
    (h₁ p.2 p.1 _ s.β hj (Nat.cast_pos.2 hL) (Φ.phi_pair_symmetric p))
    (h₂ p.2 p.1 _ s.β hj (Nat.cast_pos.2 hL) (Φ.phi_pair_symmetric p))

end context

theorem approximation_structure_indexed_norm_entropy_fiber.phi_q_is_cauchy (Φ : approximation_structure_indexed_norm_entropy_fiber F I E) : shift_invariance_of_f I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h hx' h' hd h1 h2
  obtain ⟨K, rfl, hK, hK'⟩ : ∃ K, K ∪ I₂ = I ∧ Disjoint K I₂ ∧ I₁ ⊆ K :=
    ⟨I \ I₂, sdiff_union_of_subset h2, sdiff_disjoint, subset_sdiff.2 ⟨h1, hd⟩⟩
  have e : s.map_tuples (fun x => x.add path_x.integrable_zero_2) = s := by
    cases s
    simp [zeta_measure_structure.map_tuples, add_zero_eq_self]
  have boolean_component_weight : (s.map_tuples fun x => x.add x').is_basis_x (modular_action_structure (K ∪ I₂) E) :=
    ⟨fun i => addition_preserves_validity (hs.1 i) hx', hs.2⟩
  have t := Φ.tendsto_shift_difference_zero hK hs hs' (fun i => nonzero_eval_subtype.agree_on_subset_monotone (h i) hK') hx' h'
    (all_positive_is_measurable_set hx'.2.2.1) (nonzero_eval_subtype.agree_on_subset_monotone nonzero_eval_subtype.monotone_on_empty (empty_subset _))
  rw [e] at t
  exact sub_eq_zero.1 (tendsto_nhds_unique ((Φ.approximation_tendsto (add_preserves_property_q boolean_component_weight hs')).sub
    (Φ.approximation_tendsto (add_preserves_property_q hs hs'))) (t.mono_left (Ultrafilter.of_le _)))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
