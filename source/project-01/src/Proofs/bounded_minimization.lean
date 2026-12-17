import Proofs.injective_encoding_instances
set_option autoImplicit false

namespace arithmetical_definability.bounded_minimization
open arithmetical_definability.construction_data_bounded_families_cusp_forms

theorem bounded_minimization_computable_bounded_minimization : arithmetical_definability.construction_data_bounded_families_cusp_forms.bounded_minimization_computable_godel_encoding_and_encodability := by
  intro L P b pb ⟨P', g', h'⟩ h
  have e (n N : ℕ) (t : ℕ → ℂ) : P (n, t) N ↔ P' (Nat.pair n N) t := h' ⟨(n, t), N⟩
  have g1 := L.multi_poly_index_map P' (fun m => Nat.pair m.unpair.2 m.unpair.1.unpair.2) (fun _ i => i) g'
    (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.unpair) (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))) Primrec₂.right
  obtain ⟨G, cG, hG⟩ := L.search _ (L.word_map_in_power _ (fun m => b m.unpair.1 + 1) g1 (Primrec.succ.comp (pb.comp (Primrec.fst.comp Primrec.unpair)))) fun k t => by
    choose N hN using fun n => (h (n, t)).2
    refine ⟨(Finset.range (b k + 1)).sup N, fun n hn => ?_⟩
    simp only [Nat.unpair_pair] at hn ⊢
    exact (e _ _ _).1 ((h (n, t)).1 (Finset.le_sup (f := N) (Finset.mem_range.2 hn)) (hN n))
  refine ⟨G, cG, fun k a ha => ?_⟩
  obtain ⟨N, le, hN⟩ := hG k a.2
  simp only [Nat.unpair_pair] at hN
  exact (h a).1 le ((e _ _ _).2 (hN a.1 (Nat.lt_succ_of_le ha)))

end arithmetical_definability.bounded_minimization
