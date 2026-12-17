import Proofs.graded_trace_commutator

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical

theorem graded_structure_implication_chain : derivation_and_valuation_properties := by
  intro hb hc hw he k A B ι _ _ _ Y n state_type_bounded_approximation_arrays Γ π D e r q T T₀ T₁ T₂ α α₀ α₁ α₂ N τ hg h h₀ h₁ h₂ hT hα hτ
  obtain ⟨s, hs, homogeneous_form_eval_diophantine_approximation_main_2⟩ := he k A B ι Y n state_type_bounded_approximation_arrays Γ π D e r q T α N τ hg h hα hτ
  obtain ⟨D', N', b⟩ := h.convolution_identity_D
  obtain ⟨D₀, N₀, b₀⟩ := h₀.convolution_identity_D
  obtain ⟨D₁, N₁, b₁⟩ := h₁.convolution_identity_D
  obtain ⟨D₂, N₂, b₂⟩ := h₂.convolution_identity_D
  have up : ∀ {U E n'}, Y.bounded_shift_condition U E n' → E ⊆ D' ∪ D₀ ∪ D₁ ∪ D₂ → n' ≤ N' + N₀ + N₁ + N₂ →
      Y.bounded_shift_condition U (D' ∪ D₀ ∪ D₁ ∪ D₂) (N' + N₀ + N₁ + N₂) := fun u h1 h2 => ((hb k A B Y).2.2 _ _ _ u).1 _ _ h1 h2
  have c := up b (fun x hx => by simp [hx]) (by omega)
  have c₀ := up b₀ (fun x hx => by simp [hx]) (by omega)
  have c₁ := up b₁ (fun x hx => by simp [hx]) (by omega)
  have c₂ := up b₂ (fun x hx => by simp [hx]) (by omega)
  have e1 := (hc k A B Y s T T _ _ hs c c).1
  have e2 := (hc k A B Y s _ _ _ _ hs (((hb k A B Y).2.2 _ _ _ c₀).2.1 _ c₂)
    (((hb k A B Y).2.2 _ _ _ c).2.1 _ c₁)).1
  have eval_one_neg_three_sum_twelve := hw k A B Y s n _ _ _ _ hs h₀ h₂
  have eval_one_plus_three_sum_twelve := hw k A B Y s n _ _ _ _ hs h h₁
  rw [← hT, e1] at e2
  push_cast at homogeneous_form_eval_diophantine_approximation_main_2 ⊢
  linear_combination 6 * e2 + eval_one_neg_three_sum_twelve + eval_one_plus_three_sum_twelve - 6 * homogeneous_form_eval_diophantine_approximation_main_2

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
