import Proofs.divisor_valuation_degree_2

noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.divisor_valuation_degree
open reduced_basis_valuation
open scoped Classical

theorem filter_card_eq_list_count {α : Type} (l : List α) (P : α) :
    ((Finset.univ : Finset (Fin l.length)).filter (fun i => P = l.get i)).card = l.count P := by
  have h1 : (Finset.univ.val.map l.get : Multiset α) = (l : Multiset α) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  rw [← Multiset.coe_count, ← h1, Multiset.count_map]
  rfl

theorem filter_card_eq_count_with_cast {α : Type} (l : List α) (e : ℕ) (hl : l.length = e) (P : α) :
    ((Finset.univ : Finset (Fin e)).filter
      (fun i => P = l.get (Fin.cast hl.symm i))).card = l.count P := by
  subst hl
  exact filter_card_eq_list_count l P

theorem sum_filter_card_le_length {α : Type} {e : ℕ} (Q : Fin e → α) (s : Finset α) :
    ∑ P ∈ s, (Finset.univ.filter fun i => Q i = P).card ≤ e := by
  have h := Finset.card_eq_sum_card_fiberwise (f := Q)
    (s := Finset.univ.filter fun i => Q i ∈ s) (t := s)
    (by intro x hx; exact (Finset.mem_filter.mp hx).2)
  calc ∑ P ∈ s, (Finset.univ.filter fun i => Q i = P).card
      = ∑ P ∈ s, ((Finset.univ.filter fun i => Q i ∈ s).filter fun i => Q i = P).card :=
        Finset.sum_congr rfl fun P hP => by
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; exact ⟨h ▸ hP, h⟩
          · exact fun h => h.2
    _ = (Finset.univ.filter fun i => Q i ∈ s).card := h.symm
    _ ≤ e := (Finset.card_filter_le _ _).trans (by simp)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (L : conjecture_bundle_reduced_basis_valuation)
include L

theorem valuation_le_iff_factorization (f : K) (e : ℕ) : element_degree_as_nat k f ≤ e ↔ ∃ Q : Fin e → valuation_subring_data_reduced_basis_valuation k K, ∀ P,
    ∃ A : Finset (Fin e), (∀ i ∈ A, Q i = P) ∧ P.upper_tail_sup (-A.card) f := by
  constructor
  · intro h
    haveI : Infinite (valuation_subring_data_reduced_basis_valuation k K) := L.infinitely_many_valuations_2 k K
    obtain ⟨P0⟩ : Nonempty (valuation_subring_data_reduced_basis_valuation k K) := inferInstance
    by_cases hf : f = 0
    · exact ⟨fun _ => P0, fun P => ⟨∅, by simp, Or.inl hf⟩⟩
    let s := (reduced_basis_valuation.property_closed_under_division k f).support
    have hs : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion f ≠ 0 → P ∈ s := fun P h => mem_prime_factors_iff L hf h
    let M : Multiset (valuation_subring_data_reduced_basis_valuation k K) := ∑ P ∈ s, Multiset.replicate (-P.to_fin_conversion f).toNat P
    have hcard : Multiset.card M ≤ e := by
      have h1 : (Multiset.card M : ℤ) = element_degree_as_nat k f := by
        rw [integer_val_as_sum_neg_valuations L hf s hs]
        simp only [M, Multiset.card_sum, Multiset.card_replicate]
        push_cast
        exact Finset.sum_congr rfl fun P _ => by simp only [max_def]; split_ifs <;> omega
      omega
    have h_factorization_11 : ∀ P, (-P.to_fin_conversion f).toNat ≤ Multiset.count P M := by
      intro P
      by_cases hP : P ∈ s
      · have hle : Multiset.replicate (-P.to_fin_conversion f).toNat P ≤ M :=
          Finset.single_le_sum (f := fun P : valuation_subring_data_reduced_basis_valuation k K => Multiset.replicate (-P.to_fin_conversion f).toNat P)
            (fun _ _ => Multiset.zero_le _) hP
        have := Multiset.count_le_of_le P hle
        rwa [Multiset.count_replicate_self] at this
      · have : P.to_fin_conversion f = 0 := by
          by_contra h0; exact hP (hs P h0)
        rw [this]; simp
    let l := M.toList ++ List.replicate (e - Multiset.card M) P0
    have hl : l.length = e := by
      simp only [l, List.length_append, Multiset.length_toList, List.length_replicate]; omega
    refine ⟨fun i => l.get (Fin.cast hl.symm i), fun P =>
      ⟨Finset.univ.filter (fun i => P = l.get (Fin.cast hl.symm i)),
        fun i hi => (Finset.mem_filter.mp hi).2.symm, ?_⟩⟩
    right
    rw [filter_card_eq_count_with_cast l e hl P]
    have h2 : Multiset.count P M ≤ l.count P := by
      have : Multiset.count P M ≤ Multiset.count P (l : Multiset (valuation_subring_data_reduced_basis_valuation k K)) := by
        apply Multiset.count_le_of_le
        simp only [l, ← Multiset.coe_add, Multiset.coe_toList]
        exact Multiset.le_add_right _ _
      rwa [Multiset.coe_count] at this
    have := h_factorization_11 P
    omega
  · rintro ⟨Q, hQ⟩
    by_cases hf : f = 0
    · rw [hf, integer_valuation_zero_divisor_valuation_degree]; exact Nat.zero_le _
    let s := (reduced_basis_valuation.property_closed_under_division k f).support
    have hs : ∀ P : valuation_subring_data_reduced_basis_valuation k K, P.to_fin_conversion f ≠ 0 → P ∈ s := fun P h => mem_prime_factors_iff L hf h
    choose A hA1 hA2 using hQ
    have h1 : (element_degree_as_nat k f : ℤ) ≤ ∑ P ∈ s, ((Finset.univ.filter fun i => Q i = P).card : ℤ) := by
      rw [integer_val_as_sum_neg_valuations L hf s hs]
      refine Finset.sum_le_sum fun P _ => ?_
      have hc : (A P).card ≤ (Finset.univ.filter fun i => Q i = P).card :=
        Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA1 P i hi⟩
      rcases hA2 P with h | h
      · exact absurd h hf
      simp only [max_def]; split_ifs <;> omega
    have h3 : (∑ P ∈ s, ((Finset.univ.filter fun i => Q i = P).card : ℤ)) ≤ e := by
      exact_mod_cast sum_filter_card_le_length Q s
    zify; linarith

end bounded_height_framework.algebraic_independence_bounding.divisor_valuation_degree
