module
public import Proofs.recursive_height_bound_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem.recursive_height_bound_chain
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

private theorem height_bound_invariant_under_rename {ι κ : Type} (e : ι ≃ κ) {k Q : ℕ} {J : ℝ} {H : MvPolynomial ι ℤ}
    (h : bounded_height_framework.height_bound_algebraic_independence k Q J H) : bounded_height_framework.height_bound_algebraic_independence k Q J (rename e H) := by
  refine ⟨(totalDegree_rename_le _ _).trans h.1, fun d => ?_⟩
  have hd : d = Finsupp.mapDomain e (Finsupp.mapDomain e.symm d) := by
    rw [← Finsupp.mapDomain_comp, e.self_comp_symm, Finsupp.mapDomain_id]
  rw [hd, coeff_rename_mapDomain _ e.injective]
  exact h.2 _

theorem from_bounded_approximation_arrays : transcendental_integrability := by
  classical
  intro field_ext_intro h_growth_lower_bound_2 h_intro_assumption 𝒢 a X L A J τ _ ω hcard hA h_intro_hypothesis_3
  obtain ⟨hsa, h_a_le_l, hL, hX, m, hm, hrel⟩ := h_intro_hypothesis_3
  obtain ⟨U, X', L', m', h_property_6, existence_n_tau, h_remaining_4, ⟨ρ, hρ, het⟩, hm', h_generic⟩ :=
    h_intro_assumption 𝒢.s τ a X L A m J (𝒢.z.val ∘ 𝒢.T) ω hcard hA h_a_le_l hL hX hm hrel
  have hX' : 2 ≤ X' := hX.trans h_property_6
  have card_ge_two : card (Fin 𝒢.s) + card τ ≤ 2 ^ a := by
    rw [Fintype.card_fin]; exact hcard.trans (Nat.lt_two_pow_self).le
  obtain ⟨𝒢', ε, c, e, hc, he, hT, -⟩ :=
    h_growth_lower_bound_2 ℚ ℚ 𝒢 a X' L' (Fin 𝒢.s) τ 𝒢.T U ρ ω hsa (h_a_le_l.trans existence_n_tau) hX' card_ge_two
      (fun k => ((field_ext_intro ℚ 𝒢 a X' L').2.1 hX').2 k) hρ het
  have hs' : 𝒢'.s ≤ 𝒢.s + card τ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at h
    rw [← h]
    exact Nat.add_le_add_left (Finset.card_le_univ U) _
  have complex_sign_to_zmod2 : 𝒢'.z.val ∘ 𝒢'.T = Sum.elim (𝒢.z.val ∘ 𝒢.T) (ω ∘ Subtype.val) ∘ e.symm := by
    funext k
    obtain ⟨j, rfl⟩ := e.surjective k
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rcases j with i | u
    · rw [he, ε.coord, (ε.val _ (𝒢.mem i)).2]
      rfl
    · rw [hT]
      exact (hc u).2
  refine ⟨𝒢', ε, c, X', L' + threshold_power a 1, h_property_6, existence_n_tau.trans (Nat.le_add_right _ _), h_remaining_4, hs',
    fun i => (hc i), fun k hk => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := e.surjective k
    rcases j with i | u
    · exact absurd ⟨i, (he i).symm⟩ hk
    · exact ⟨u, (hT u).symm⟩
  · refine ⟨hs'.trans hcard, (h_a_le_l.trans existence_n_tau).trans (Nat.le_add_right _ _), by omega, hX', m', hm',
      fun H hH height_and_eval_zero => ?_⟩
    rw [complex_sign_to_zmod2, ← aeval_rename]
    exact h_generic _ ((rename_injective _ e.symm.injective).ne_iff.2 (by simpa using hH)) (height_bound_invariant_under_rename e.symm height_and_eval_zero)

end bounded_height_framework.V.height_bound_roth_theorem.recursive_height_bound_chain
