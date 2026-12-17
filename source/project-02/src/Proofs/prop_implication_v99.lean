import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem main_3 : implies_fg_condition := by
  intro hC hG hD L Ω F _ _ _ _ _ b hb _ w z hw r
  have implies_E := ((hG L Ω F b hb w z).2 hw).2.2.1
  obtain ⟨D, hD1⟩ := hC.exists_derivation_unit Ω F z implies_E
  have con : ∀ f, w (D f) ≤ w f := hD L Ω F b hb w z (D.restrictScalars ℤ) hw (hC.derivation_negativity_degree Ω F z implies_E).1
    (fun c => by simp) (by simp [hD1])
  have ker : ∀ f, D f = 0 → ∃ c, f = algebraMap Ω F c := fun f h => by_contra fun hh => by
    obtain ⟨D', h1⟩ := hC.exists_derivation_unit Ω F f fun c hc => hh ⟨c, hc⟩
    rw [hC.derivation_scaling_value Ω F D' D f h1, h] at hD1
    simp at hD1
  have smul_2 : ∀ (c : Ω) f, w (c • f) = b c * w f := fun c f => by rw [Algebra.smul_def, map_mul, (hw c).1]
  induction r with
  | zero => exact fun _ _ => ⟨0, fun _ j => j.elim0⟩
  | succ r ih =>
    intro e he
    have e0 := he.ne_zero 0
    have key : ∀ a : Fin (r + 1) → Ω, (∑ k, a k • e k) / e 0 = algebraMap Ω F (a 0) + ∑ k : Fin r,
        a k.succ • (e k.succ / e 0) := fun a => by
      simp only [Fin.sum_univ_succ, add_div, Finset.sum_div, Algebra.smul_def, mul_div_assoc, div_self e0, mul_one]
    obtain ⟨C, hC'⟩ := ih (fun k => D (e k.succ / e 0)) (Fintype.linearIndependent_iff.2 fun a ha j => by
      obtain ⟨c, hc⟩ := ker (∑ k, a k • (e k.succ / e 0)) (by simpa only [map_sum, D.map_smul] using ha)
      have := key (Fin.cons (-c) a)
      simp only [Fin.cons_zero, Fin.cons_succ, hc, map_neg, neg_add_cancel, div_eq_zero_iff, e0, or_false] at this
      exact Fintype.linearIndependent_iff.1 he _ this j.succ)
    obtain ⟨M, gram_determinant_properties, hM⟩ : ∃ M : ℝ≥0, 1 ≤ M ∧ ∀ k : Fin r, w (e k.succ / e 0) ≤ M :=
      ⟨max 1 (Finset.univ.sup fun k : Fin r => w (e k.succ / e 0)), le_max_left _ _, fun k => le_max_of_le_right
        (Finset.le_sup (f := fun k : Fin r => w (e k.succ / e 0)) (Finset.mem_univ k))⟩
    refine ⟨(max 1 C * M) / w (e 0), fun a j => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← map_div₀, mul_right_comm]
    have h1 : ∀ k : Fin r, b (a k.succ) ≤ max 1 C * w ((∑ k, a k • e k) / e 0) := fun k => by
      refine (hC' (fun k => a k.succ) k).trans (mul_le_mul' (le_max_right _ _) ((con _).trans' (le_of_eq ?_)))
      simp only [key, map_add, map_sum, D.map_smul, D.map_algebraMap, zero_add]
    refine Fin.cases ?_ (fun k => (h1 k).trans (le_mul_of_one_le_right' gram_determinant_properties)) j
    rw [← (hw (a 0)).1, eq_sub_of_add_eq (key a).symm]
    exact w.map_sub_le ((le_mul_of_one_le_left' (le_max_left _ _)).trans (le_mul_of_one_le_right' gram_determinant_properties))
      (w.map_sum_le fun k _ => by rw [smul_2]; exact mul_le_mul' (h1 k) (hM k))

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
