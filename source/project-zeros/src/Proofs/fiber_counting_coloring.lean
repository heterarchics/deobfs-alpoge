module

public import Proofs.augmented_filter_family

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.uniform_bounded_frequency
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.sub_base_case
variable {J E H : Type} [Fintype J] [Fintype E] [Fintype H]

lemma fiber_mod_count_bound (S : J → Prop) (h i : ℕ) :
    h * counting_of_predicate (fun j => S j ∧ rank_in_subset S j % h = i) ≤ counting_of_predicate S + h := by
  have k : counting_of_predicate (fun j => S j ∧ rank_in_subset S j % h = i) ≤ counting_of_predicate S / h + 1 := by
    refine (card_le_card_of_injOn (fun j => rank_in_subset S j / h) (t := range (counting_of_predicate S / h + 1))
      (fun j hj => ?_) fun a ha b hb e => ?_).trans_eq (card_range _)
    · simp at hj ⊢
      exact Nat.div_le_div_right (enumeration_index_lt_card (S := S) hj.1).le
    · simp at ha hb
      refine enumeration_index_injective ha.1 hb.1 ?_
      rw [← Nat.div_add_mod (rank_in_subset S a) h, ← Nat.div_add_mod (rank_in_subset S b) h, ha.2, hb.2]
      exact congrArg (h * · + i) e
  nlinarith [Nat.mul_div_le (counting_of_predicate S) h]

lemma fiber_decomposition_by_map (S : J → Prop) (b : J → H) : counting_of_predicate S = ∑ v, counting_of_predicate fun j => S j ∧ b j = v := by
  simp only [card_eq_sum_indicator]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by by_cases hs : S j <;> simp [hs]

lemma bool_split_count (p : J × Bool → Prop) :
    counting_of_predicate p = counting_of_predicate (fun j => p (j, true)) + counting_of_predicate fun j => p (j, false) := by
  simp only [card_eq_sum_indicator, Fintype.sum_prod_type_right, Fintype.sum_bool]

private lemma pair_fiber_mod_bound (a b : J → H) (u : H) (i : ℕ) :
    card H * counting_of_predicate (fun j => a j = u ∧ rank_in_subset (fun i => a i = a j ∧ b i = b j) j % card H = i) ≤
      counting_of_predicate (a · = u) + card H * card H := by
  rw [fiber_decomposition_by_map _ b, fiber_decomposition_by_map (a · = u) b, mul_sum]
  calc _ ≤ ∑ v, (counting_of_predicate (fun j => a j = u ∧ b j = v) + card H) := sum_le_sum fun v _ =>
        (Nat.mul_le_mul_left _ (count_monotonicity fun j ⟨⟨h1, h2⟩, h3⟩ =>
          ⟨⟨h1, h3⟩, by simpa [h1, h3] using h2⟩)).trans (fiber_mod_count_bound (fun j => a j = u ∧ b j = v) _ i)
    _ = _ := by simp [sum_add_distrib]

lemma exists_coloring_fiber_bound [Nonempty H] (p : J × Bool → H) : ∃ c : J → H, ∀ u w,
    card H * counting_of_predicate (fun e => p e = u ∧ c e.1 = w) ≤ counting_of_predicate (p · = u) + 2 * (card H * card H) := by
  refine ⟨fun j => (Fintype.equivFin H).symm
    ⟨rank_in_subset (fun i => p (i, true) = p (j, true) ∧ p (i, false) = p (j, false)) j % card H,
      Nat.mod_lt _ Fintype.card_pos⟩, fun u w => ?_⟩
  have := pair_fiber_mod_bound (fun j => p (j, true)) (fun j => p (j, false)) u (Fintype.equivFin H w)
  have := pair_fiber_mod_bound (fun j => p (j, false)) (fun j => p (j, true)) u (Fintype.equivFin H w)
  simp only [and_comm (b := p (_, true) = p (_, true))] at this
  simp only [bool_split_count, Equiv.symm_apply_eq, Fin.ext_iff] at *
  nlinarith

lemma curry_at_pair [AddCommGroup H] {r β : ℕ} {p c : E → H}
    (h : ∀ u w, counting_of_predicate (fun e => p e = u ∧ c e = w) ≤ r * β) :
    ∃ s : E → (Fin r × H) × Fin β,
      (fun e => (p e, s e)).Injective ∧ ∀ e, p e + (s e).1.2 = c e := by
  have hσ : ∀ e, rank_in_subset (fun i => p i = p e ∧ c i = c e) e < r * β := fun e =>
    (enumeration_index_lt_card ⟨rfl, rfl⟩).trans_le (h _ _)
  refine ⟨fun e => let σ := finProdFinEquiv.symm ⟨_, hσ e⟩; ((σ.1, c e - p e), σ.2),
    fun e e' he => ?_, fun e => by simp⟩
  simp only [Prod.mk.injEq] at he
  obtain ⟨hp, ⟨h1, hc⟩, h2⟩ := he
  rw [hp, sub_left_inj] at hc
  have k := congrArg Fin.val (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
  simp only [hp, hc] at k
  exact enumeration_index_injective ⟨hp, hc⟩ ⟨rfl, rfl⟩ k

lemma exists_r_bounding_M (M : ℕ) {h β : ℕ} (hh : 0 < h) (hβ : 0 < β) :
    ∃ r, M ≤ h * (r * β) ∧ h * (r * β) ≤ M + h * β := by
  have := Nat.lt_mul_div_succ M (Nat.mul_pos hh hβ)
  exact ⟨M / (h * β) + 1, by nlinarith, by nlinarith [Nat.mul_div_le M (h * β)]⟩

lemma polynomial_bound_from_constraints {h r β d ld C M t : ℕ} (hC : ld * d ≤ C * β) (hr : h * (r * β) ≤ M + t) :
    d * (h * (d * (r * h * ld) ^ 2)) ≤ C ^ 2 * (2 * (h * M ^ 2) + 2 * (h * t ^ 2)) := by
  calc _ = h * (r * h) ^ 2 * (ld * d) ^ 2 := by ring
    _ ≤ h * (r * h) ^ 2 * (C * β) ^ 2 := by gcongr
    _ = C ^ 2 * h * (h * (r * β)) ^ 2 := by ring
    _ ≤ C ^ 2 * h * (2 * (M ^ 2 + t ^ 2)) := by
      gcongr; exact (pow_le_pow_left₀ (Nat.zero_le _) hr 2).trans add_sq_le
    _ = _ := by ring

lemma conditional_sum_squared_bound (a b : J → H) : ∑ u, counting_of_predicate (fun e : J × Bool => cond e.2 a b e.1 = u) ^ 2 ≤
    2 * (∑ u, counting_of_predicate (a · = u) ^ 2 + ∑ u, counting_of_predicate (b · = u) ^ 2) := by
  simp only [bool_split_count, cond_true, cond_false]
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun u _ => add_sq_le

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.uniform_bounded_frequency
