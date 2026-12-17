import Proofs.valuation_size_bounds
import Proofs.log_sup_size_bounds

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module Set
open scoped NNReal Classical

theorem combined_axioms_imply_rank_characterization_valuation_implication_chain_2_2 : combined_axioms_imply_rank_characterization_valuation_implication_chain_2_3 := by
  rintro ad F M _ _ _ _ ⟨L, Ω, _, _, _, t, i, hb, hi, rfl⟩
  have hM := ad.mean L Ω t hb
  have hs := fun A : Finset M => (schneider_transcendence_height.log_sup_size_bounds.valid_frame_to_embedding hM i A).1
  refine ⟨fun A B S h => ?_, fun A B ⟨f, pair_zero_eq_encode_decode_state, hf⟩ => ?_⟩
  · refine Eq.trans (congrArg step_mean (funext fun b => ?_)) (hM.integral_axioms_2.add _ _ (hs A) (hs B))
    exact congrFun h (b.1.comap i)
  · have h0 := (map_ne_zero i).2 pair_zero_eq_encode_decode_state
    obtain ⟨h1, h2⟩ := hM.product _ h0
    refine (hM.integral_axioms_2.mono hM.both (hs A) (hM.map₂ (· + ·) _ _ (by simp) (hs B) h1) fun b => ?_).trans
      ((hM.integral_axioms_2.add _ _ (hs B) h1).trans (by rw [h2, add_zero, ht])).le
    have h3 := hf (b.1.comap i) fun c hc => by
      obtain ⟨l, hl⟩ := hi c
      rw [Valuation.comap_apply, hl]
      exact b.2.1 l fun e => hc (by simpa [e] using hl)
    have h4 : Real.log (b.1 (i f)) ≤ norm_of_finset id B (b.1.comap i) - norm_of_finset id A (b.1.comap i) :=
      (Real.log_le_iff_le_exp (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 h0)))).2 h3
    change norm_of_finset id A (b.1.comap i) ≤ norm_of_finset id B (b.1.comap i) + -Real.log (b.1 (i f))
    linarith

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
