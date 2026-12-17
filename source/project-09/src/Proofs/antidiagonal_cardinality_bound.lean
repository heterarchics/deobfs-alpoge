import Proofs.adjugate_height_bound_2

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.adjugate_height_bound

namespace antidiagonal_card_bound_prop

theorem mem_antidiagonal_iff_degree_eq (q D : ℕ) (μ : Fin q →₀ ℕ) : μ ∈ antidiagonal_finsupp q D ↔ μ.degree = D := by
  rw [antidiagonal_finsupp, Finset.mem_map_equiv, Finset.Nat.mem_antidiagonalTuple, Finsupp.degree_eq_sum]
  rfl

theorem injOn_castSucc_antidiagonal (q' D : ℕ) :
    Set.InjOn (fun v : Fin (q' + 1) → ℕ => fun i : Fin q' => v i.castSucc)
      (Finset.Nat.antidiagonalTuple (q' + 1) D) := by
  intro v boolean_component_weight w hw hvw
  simp only [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple,
    Fin.sum_univ_castSucc] at boolean_component_weight hw
  have h_analytic : ∀ i : Fin q', v i.castSucc = w i.castSucc := fun i => congrFun hvw i
  have hsum : ∑ i : Fin q', v i.castSucc = ∑ i : Fin q', w i.castSucc :=
    Finset.sum_congr rfl fun i _ => h_analytic i
  funext i
  refine Fin.lastCases ?_ (fun j => h_analytic j) i
  omega

theorem antidiagonal_tuple_card_bound (q' D : ℕ) :
    (Finset.Nat.antidiagonalTuple (q' + 1) D).card ≤ (D + 1) ^ q' := by
  have h := Finset.card_le_card_of_injOn (fun v : Fin (q' + 1) → ℕ => fun i : Fin q' => v i.castSucc)
    (t := Fintype.piFinset fun _ : Fin q' => Finset.range (D + 1)) ?_ (injOn_castSucc_antidiagonal q' D)
  · simpa [Fintype.card_piFinset] using h
  · intro v boolean_component_weight
    simp only [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple] at boolean_component_weight
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have := Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.castSucc)
    omega

end antidiagonal_card_bound_prop

open antidiagonal_card_bound_prop in
theorem instance_adjugate_height_bound : antidiagonal_card_bound_prop := by
  intro q D
  refine ⟨mem_antidiagonal_iff_degree_eq q D, fun hq => ?_⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [antidiagonal_finsupp, Finset.card_map, Nat.add_sub_cancel]
  exact antidiagonal_tuple_card_bound q' D

end bounded_height_framework.decomposition_data_divisor_weight_renamings.adjugate_height_bound
