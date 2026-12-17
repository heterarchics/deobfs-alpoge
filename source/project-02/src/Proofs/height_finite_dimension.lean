import Proofs.adelic_height_approximation

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Height

open Module
open scoped NNReal

namespace height_finite_dimension

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem bounded_height_implies_finite_dim {ν : ring_hom_data L t → V → ℝ≥0} {W : Submodule Ω V} (h : admissible_norm ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, he, -⟩ := h
  subst he
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem norm_bot_eq_zero (hA : combined_axioms_bundle) (hB : transcendental_extension_setup L t) (ν : ring_hom_data L t → V → ℝ≥0) :
    volume_of_submodule ν (⊥ : Submodule Ω V) = 0 := by
  have frame_derivative_formula : ∀ b : ring_hom_data L t, neg_log (atom_2 Ω (ν b) (lift_to_extended_index (⊥ : Submodule Ω V))) = neg_log (b.1 1) := by
    intro b
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by rw [finrank_bot]; infer_instance
    simp [atom_2]
  simp only [volume_of_submodule, frame_derivative_formula]
  exact ((hA.mean L Ω t hB).product 1 one_ne_zero).2

end height_finite_dimension

theorem height_main_theorem_height_implication_chain : height_implication_chain_5 := by
  intro hA L Ω _ _ _ t hB V _ _ ν W a hW
  have hD := hA.degree L Ω t hB V V V
  have := height_finite_dimension.bounded_height_implies_finite_dim hW
  refine ⟨height_finite_dimension.norm_bot_eq_zero hA hB ν, fun a' ha h U hU => ?_, fun W' hW' hr h hd U hU => ?_,
    fun v frame_derivative_formula cons_le_sum_pairs U hU => ?_⟩
  · have h1 := h U hU
    have h2 : (finrank Ω U : ℝ) ≤ finrank Ω W := by exact_mod_cast Submodule.finrank_mono hU
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 h2)]
  · have : FiniteDimensional Ω W' := Submodule.finiteDimensional_of_le hW'
    have : FiniteDimensional Ω U := Submodule.finiteDimensional_of_le hU
    have hrR : (finrank Ω W : ℝ) = finrank Ω W' + 1 := by exact_mod_cast hr
    by_cases hUW : U ≤ W'
    · have h1 := h U hUW
      rw [hrR]
      linarith
    · have hsup : U ⊔ W' = W := by
        apply Submodule.eq_of_le_of_finrank_eq (sup_le hU hW')
        have hlt : W' < U ⊔ W' := lt_of_le_of_ne le_sup_right fun h => hUW (by rw [h]; exact le_sup_left)
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        have h2 := Submodule.finrank_mono (sup_le hU hW')
        omega
      have hsub := hD.norm_from_rows_subtraction_inequality ν U W' (by rw [hsup]; exact hW)
      rw [hsup] at hsub
      have h1 := h (U ⊓ W') inf_le_right
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq U W'
      rw [hsup] at hdim
      have finrank_additivity : (finrank Ω W : ℝ) + finrank Ω (U ⊓ W' : Submodule Ω V) = finrank Ω U + finrank Ω W' := by
        exact_mod_cast hdim
      have h3 : (finrank Ω W' : ℝ) - finrank Ω (U ⊓ W' : Submodule Ω V) = finrank Ω W - finrank Ω U := by
        linarith
      rw [h3] at h1
      linarith
  · have hl := (hD.line ν W v hW frame_derivative_formula cons_le_sum_pairs).2
    have h1 : finrank Ω (Ω ∙ v) = 1 := finrank_span_singleton cons_le_sum_pairs
    have : FiniteDimensional Ω U := Submodule.finiteDimensional_of_le hU
    have h2 := Submodule.finrank_mono hU
    rw [h1] at h2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with h0 | h0
    · have h_bound_49 : U = ⊥ := Submodule.finrank_eq_zero.1 h0
      subst h_bound_49
      rw [h1, h0, height_finite_dimension.norm_bot_eq_zero hA hB ν, hl]
      simp
    · have extension_defect : U = Ω ∙ v := Submodule.eq_of_le_of_finrank_eq hU (by rw [h0, h1])
      subst extension_defect
      simp

end bounded_height_framework.reduced_basis_valuation.Height
