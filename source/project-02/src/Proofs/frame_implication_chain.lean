import Proofs.schmidt_frame_properties
import Proofs.frame_weight_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mul {k K : Type} [Field k] [Field K] [Algebra k K] {X : Frame k K} {w r : ℕ} {f : Fin r → K}
    (h : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X w f) {c : Matrix (Fin r) (Fin r) k} (hc : c.det ≠ 0) : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X w fun i => ∑ j, c i j • f j := by
  have hi : LinearIndependent k fun i => ∑ j, c i j • f j := by
    have h1 := (Matrix.linearIndependent_rows_iff_isUnit (A := c)).mpr
      ((Matrix.isUnit_iff_isUnit_det c).mpr (Ne.isUnit hc))
    exact h1.map' (Fintype.linearCombination k f)
      (LinearMap.ker_eq_bot.mpr h.1.fintypeLinearCombination_injective)
  refine ⟨hi, ?_⟩
  rw [← h.2]
  have := FiniteDimensional.span_of_finite k (Set.finite_range f)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [finrank_span_eq_card hi, finrank_span_eq_card h.1]

theorem eight_implication_chain_theorem : implication_chain_to_main_conjecture_and_valuation_frame_4 := by
  intro sp en no k K _ _ _ _ g n₀ n₁ m s r N L L' L₁ z X b e u hf hm hL' hL₁ A q c hc
  obtain ⟨M, Q, hQ⟩ := en k K X s b hf.branch L
  obtain ⟨M', Q', hQ'⟩ := en k K X s b hf.branch L'
  obtain ⟨M₁, Q₁, hQ₁⟩ := en k K X s b hf.branch L₁
  obtain ⟨⟨f₁, h₁⟩, h⟩ := exists_power_basis sp X hf.genus_2 hf.low.1
  obtain ⟨f, h⟩ := h m hm
  obtain ⟨σ', f', a1, a2⟩ := (no k K X s b hf.branch L' m M' Q' _ f (by omega) hL' hQ' (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h) h).1
  obtain ⟨σ₁, f₁', exponential_size_bound, product_le_exponential⟩ := (no k K X s b hf.branch L₁ 1 M₁ Q₁ _ f₁ one_pos hL₁ hQ₁ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h₁) h₁).1
  have hw := (weight_ge_two n₀ n₁).2.2.2.2
  have shift_two_2 (f : Fin (dim g (2 * n₀ + n₁ + 1)) → K) (h : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X _ f) :=
    no k K X s b hf.branch L _ M Q _ f (Nat.succ_pos _) hf.submodule_family_from_aux.1 hQ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h) h
  obtain ⟨σ, e', c1, c2⟩ := (shift_two_2 _ (hf.basis _ hw).1).1
  have hb (ν w) (hw : w ∈ weight_set n₀ n₁) := dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mul (hf.basis w hw).1 ((hc ν).2 w hw)
  exact ⟨M, M', M₁, σ, σ', σ₁, f', f₁', Q, Q', Q₁, ⟨hf.low.1, hf.low.2.1, hf.low.2.2, hm⟩, hf.genus_2, hf.branch,
    ⟨hQ, hQ', hQ₁⟩, ⟨hf.submodule_family_from_aux.1, hL', hL₁⟩, fun ν => ⟨(hc ν).1, ((shift_two_2 _ (hb ν _ hw)).2 σ e' c1 c2).1, hb ν⟩, ⟨a1, exponential_size_bound⟩,
    a2, product_le_exponential⟩

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
