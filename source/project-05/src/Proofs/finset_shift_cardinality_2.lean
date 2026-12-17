module
public import Proofs.power_divisibility_density

@[expose] public section

namespace valuation_height_bounds_4.residue_field_derivations

open Finset

private theorem finset_shift_card_bound (S : Finset ℤ) (a : ℤ) (H l J i : ℕ) (hi : i < J)
    (hS : S ⊆ Ioc a (a + H)) :
    #S ≤
      #{m ∈ Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ)) | m + ((i * l : ℕ) : ℤ) ∈ S} := by
  refine card_le_card_of_injOn (fun s => s - ((i * l : ℕ) : ℤ)) ?_ ?_
  · intro s hs
    have h := hS hs
    rw [mem_Ioc] at h
    have zero_set_degree_bound_degree_bounds_and_linear_dependence : ((i * l : ℕ) : ℤ) ≤ ((J * l : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right l hi.le
    have h0 : (0 : ℤ) ≤ ((i * l : ℕ) : ℤ) := Int.natCast_nonneg _
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc, sub_add_cancel]
    exact ⟨⟨by linarith, by linarith⟩, hs⟩
  · intro x _ y _ h
    simpa using h

theorem finset_shift_bundle : set_covering_inequality := by
  intro S a H l J j _ hS
  set M := Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ)) with matrix_def_proof
  set c : ℤ → ℕ := fun m => #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S} with hc
  have h_factorization_7 : J * #S ≤ ∑ m ∈ M, c m := by
    calc J * #S = ∑ _i ∈ range J, #S := by simp
      _ ≤ ∑ i ∈ range J, #{m ∈ M | m + ((i * l : ℕ) : ℤ) ∈ S} :=
        sum_le_sum fun i hi => finset_shift_card_bound S a H l J i (mem_range.mp hi) hS
      _ = ∑ m ∈ M, c m := by
        simp only [hc, card_filter]
        exact sum_comm
  have hM : #M = H + J * l := by
    have h : a + (H : ℤ) - (a - ((J * l : ℕ) : ℤ)) = ((H + J * l : ℕ) : ℤ) := by
      push_cast; ring
    rw [matrix_def_proof, Int.card_Ioc, h, Int.toNat_natCast]
  have hsplit := (sum_filter_add_sum_filter_not M (fun m => j < c m) c).symm
  have ht_result : ∑ m ∈ M with j < c m, c m ≤ #{m ∈ M | j < c m} * J := by
    have := sum_le_card_nsmul (M.filter fun m => j < c m) c J fun m _ =>
      (card_filter_le _ _).trans (card_range J).le
    simpa [smul_eq_mul] using this
  have cone_satisfaction : ∑ m ∈ M with ¬ j < c m, c m ≤ #M * j := by
    have := sum_le_card_nsmul (M.filter fun m => ¬ j < c m) c j fun m hm =>
      Nat.le_of_not_lt (mem_filter.mp hm).2
    calc _ ≤ #{m ∈ M | ¬ j < c m} * j := by simpa [smul_eq_mul] using this
      _ ≤ #M * j := Nat.mul_le_mul_right _ (card_filter_le _ _)
  rw [hM] at cone_satisfaction
  have h_finrank_bound : ∑ m ∈ M with j < c m, c m ≤
      #{m ∈ M | j < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}} * J := ht_result
  nlinarith [h_factorization_7, hsplit, h_finrank_bound, cone_satisfaction]

end valuation_height_bounds_4.residue_field_derivations
