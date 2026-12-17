module
public import Proofs.squarefree_gap_density_5

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

open Finset

theorem subset_product_inequality_main : subset_product_inequality := by
  intro s k
  induction k generalizing s with
  | zero =>
    intro _ hs
    exact ⟨∅, empty_subset _, rfl, by simpa using Finset.one_le_prod hs⟩
  | succ k ih =>
    intro hcard hs
    have kernel_nonzero : s.Nonempty := card_pos.1 (by omega)
    have ha : s.min' kernel_nonzero ∈ s := min'_mem s kernel_nonzero
    have hle : ∀ p ∈ s, s.min' kernel_nonzero ≤ p := fun p hp => min'_le s p hp
    obtain ⟨t, height_one_spectrum_of_maximal, htc⟩ := exists_subset_card_eq (s := s.erase (s.min' kernel_nonzero)) (n := 3)
      (by rw [card_erase_of_mem ha]; omega)
    obtain ⟨v, hvs, hvc, hvp⟩ := ih ((s.erase (s.min' kernel_nonzero)) \ t)
      (by rw [card_sdiff_of_subset height_one_spectrum_of_maximal, card_erase_of_mem ha]; omega)
      (fun p hp => hs p (mem_of_mem_erase (mem_sdiff.1 hp).1))
    have hav : s.min' kernel_nonzero ∉ v := fun h => by simpa using (mem_sdiff.1 (hvs h)).1
    refine ⟨insert (s.min' kernel_nonzero) v, insert_subset ha
      (hvs.trans (sdiff_subset.trans (erase_subset _ _))), by rw [card_insert_of_notMem hav, hvc], ?_⟩
    have h3 : s.min' kernel_nonzero ^ 3 ≤ ∏ p ∈ t, p := by
      calc s.min' kernel_nonzero ^ 3 = ∏ _p ∈ t, s.min' kernel_nonzero := by simp [htc]
        _ ≤ ∏ p ∈ t, p := prod_le_prod fun p hp => hle p (mem_of_mem_erase (height_one_spectrum_of_maximal hp))
    rw [prod_insert hav, mul_pow, ← mul_prod_erase s _ ha, ← prod_sdiff height_one_spectrum_of_maximal]
    calc s.min' kernel_nonzero ^ 4 * (∏ p ∈ v, p) ^ 4
        ≤ s.min' kernel_nonzero * (s.min' kernel_nonzero ^ 3 * ∏ p ∈ (s.erase (s.min' kernel_nonzero)) \ t, p) := by
          rw [← mul_assoc, ← pow_succ']; exact Nat.mul_le_mul_left _ hvp
      _ ≤ s.min' kernel_nonzero * ((∏ p ∈ (s.erase (s.min' kernel_nonzero)) \ t, p) * ∏ p ∈ t, p) := by
          rw [mul_comm (∏ p ∈ (s.erase (s.min' kernel_nonzero)) \ t, p)]; gcongr

end bounded_height_framework.squarefree_gap_density
