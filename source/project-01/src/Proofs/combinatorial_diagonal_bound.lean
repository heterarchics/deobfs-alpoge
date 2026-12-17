import Proofs.witt_vector_coefficient

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open Finset

private lemma finsupp_weight_sum_decomposition {α : Type} [Fintype α] (w : α → ℕ) (f : α →₀ ℕ) :
    Finsupp.weight w f = ∑ a, f a * w a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [smul_eq_mul]

private lemma lower_triangular_entry_vanishes {p m N : ℕ} (I : spanning_communicator_condition fun _ : Fin N × Fin N => m + 1)
    (hsupp : ∀ v ∈ I.support, v.1.1.1 ≤ v.1.1.2) {i k : Fin N} (hki : k < i) :
    iterated_power_tower_bounded_height_finiteness p I (i, k) = 0 := by
  unfold iterated_power_tower_bounded_height_finiteness
  rw [finsupp_weight_sum_decomposition]
  refine Finset.sum_eq_zero fun v _ => ?_
  split_ifs with h
  · have ratio_le_sum_cross : I v = 0 := by
      by_contra kernel_nonzero
      have := hsupp v (Finsupp.mem_support_iff.2 kernel_nonzero)
      rw [h] at this
      exact absurd this (not_le.2 hki)
    simp [ratio_le_sum_cross]
  · simp

private lemma diagonal_entry_bound_witt_vector_valuation_filtration_3 {p m N : ℕ} (I : spanning_communicator_condition fun _ : Fin N × Fin N => m + 1) (i : Fin N) :
    iterated_power_tower_bounded_height_finiteness p I (i, i) ≤ I ⟨((i, i), 0), Nat.succ_pos m⟩ +
      Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I := by
  set v₀ : tree_node_tree_pullback_submodule (fun _ : Fin N × Fin N => m + 1) := ⟨((i, i), 0), Nat.succ_pos m⟩
  have hv₀ : ∑ v, (if v = v₀ then I v else 0) = I v₀ := by simp
  unfold iterated_power_tower_bounded_height_finiteness
  rw [finsupp_weight_sum_decomposition, finsupp_weight_sum_decomposition, ← hv₀, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with h he
  · subst he
    simp [v₀]
  · have hl : v.1.2 ≠ 0 := by
      intro h0
      exact he (Subtype.ext (Prod.ext h h0))
    have : p ^ v.1.2 ≤ v.1.2 * p ^ v.1.2 :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hl)
    simpa using Nat.mul_le_mul_left (I v) this
  · simp
  · simp

private lemma filter_fin_card_le_sub (N j : ℕ) :
    (univ.filter fun r : Fin N => j ≤ r.val).card ≤ N - j := by
  calc (univ.filter fun r : Fin N => j ≤ r.val).card
      = ((univ.filter fun r : Fin N => j ≤ r.val).map Fin.valEmbedding).card :=
        (card_map _).symm
    _ ≤ (Finset.Ico j N).card := by
        refine card_le_card fun x hx => ?_
        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact Finset.mem_Ico.2 ⟨ha, a.isLt⟩
    _ = N - j := Nat.card_Ico _ _

private lemma diagonal_dominance_bound {N j : ℕ} (t : Fin N → Fin N → ℕ) (P y' : ℕ)
    (ht : ∀ r k, k < r → t r k = 0) (height_bound_bilinear : ∀ r, ∑ k, t r k ≤ P)
    (hcol : ∀ k, ∑ r, t r k ≤ P)
    (h_sum_bound_12 : (N - j) * P ≤ ∑ r : Fin N with j ≤ r.val, ∑ k, t r k + y')
    (i : Fin N) (hi : j ≤ i.val) : P ≤ t i i + y' := by
  set S := univ.filter fun r : Fin N => j ≤ r.val with h_s_def_3
  set is_analytic_transition := univ.filter fun r : Fin N => i < r with h_filter
  set ge_pow_two := S.filter fun r => r < i with h_covering_filter
  have hiS : i ∈ S := by simp [S, hi]
  have i_not_in_set : i ∉ is_analytic_transition := by simp [is_analytic_transition]
  have h_erase_decomp : S.erase i = ge_pow_two ∪ is_analytic_transition := by
    ext r
    simp only [S, ge_pow_two, is_analytic_transition, mem_erase, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨kernel_nonzero, hr⟩
      rcases lt_or_gt_of_ne kernel_nonzero with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr h
    · rintro (⟨hr, h⟩ | h)
      · exact ⟨ne_of_lt h, hr⟩
      · exact ⟨ne_of_gt h, le_trans hi (le_of_lt (Fin.lt_def.1 h))⟩
  have hdisj : Disjoint ge_pow_two is_analytic_transition := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    simp only [ge_pow_two, is_analytic_transition, mem_filter, mem_univ, true_and] at hr hr'
    exact absurd (lt_trans hr.2 hr') (lt_irrefl r)
  have sum_split_diag : ∑ k, t i k = t i i + ∑ k ∈ is_analytic_transition, t i k := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    congr 1
    refine (Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
    · simp only [is_analytic_transition, mem_filter, mem_univ, true_and] at hk
      exact mem_erase.2 ⟨ne_of_gt hk, mem_univ k⟩
    · simp only [is_analytic_transition, mem_filter, mem_univ, true_and, not_lt] at hk'
      exact ht i k (lt_of_le_of_ne hk' (ne_of_mem_erase hk))
  have sum_fintype_eq_finset_sum : ∀ r ∈ is_analytic_transition, ∑ k, t r k = ∑ k ∈ is_analytic_transition, t r k := by
    intro r hr
    simp only [is_analytic_transition, mem_filter, mem_univ, true_and] at hr
    refine (Finset.sum_subset (subset_univ _) fun k _ hk => ?_).symm
    simp only [is_analytic_transition, mem_filter, mem_univ, true_and, not_lt] at hk
    exact ht r k (lt_of_le_of_lt hk hr)
  have hcols : ∑ k ∈ is_analytic_transition, t i k + ∑ r ∈ is_analytic_transition, ∑ k, t r k ≤ is_analytic_transition.card * P := by
    rw [sum_congr rfl sum_fintype_eq_finset_sum]
    calc ∑ k ∈ is_analytic_transition, t i k + ∑ r ∈ is_analytic_transition, ∑ k ∈ is_analytic_transition, t r k
        = ∑ r ∈ insert i is_analytic_transition, ∑ k ∈ is_analytic_transition, t r k := by rw [sum_insert i_not_in_set]
      _ ≤ ∑ r, ∑ k ∈ is_analytic_transition, t r k :=
          sum_le_sum_of_subset (subset_univ _)
      _ = ∑ k ∈ is_analytic_transition, ∑ r, t r k := sum_comm
      _ ≤ ∑ _k ∈ is_analytic_transition, P := sum_le_sum fun k _ => hcol k
      _ = is_analytic_transition.card * P := by rw [sum_const, smul_eq_mul]
  have hlo : ∑ r ∈ ge_pow_two, ∑ k, t r k ≤ ge_pow_two.card * P := by
    calc ∑ r ∈ ge_pow_two, ∑ k, t r k ≤ ∑ _r ∈ ge_pow_two, P := sum_le_sum fun r _ => height_bound_bilinear r
      _ = ge_pow_two.card * P := by rw [sum_const, smul_eq_mul]
  have hsplit : ∑ r ∈ S, ∑ k, t r k =
      ∑ k, t i k + (∑ r ∈ ge_pow_two, ∑ k, t r k + ∑ r ∈ is_analytic_transition, ∑ k, t r k) := by
    rw [← add_sum_erase _ _ hiS, h_erase_decomp, sum_union hdisj]
  have hcard : ge_pow_two.card + is_analytic_transition.card + 1 ≤ N - j := by
    have h1 := filter_fin_card_le_sub N j
    have h2 := card_erase_add_one hiS
    rw [h_erase_decomp, card_union_of_disjoint hdisj] at h2
    rw [← h_s_def_3] at h1
    omega
  have hmul : (ge_pow_two.card + is_analytic_transition.card + 1) * P ≤ (N - j) * P := Nat.mul_le_mul_right P hcard
  rw [hsplit, sum_split_diag] at h_sum_bound_12
  nlinarith

theorem combinatorial_diagonal_bound_witt_vector_valuation_filtration_3_3 : combinatorial_diagonal_bound_witt_vector_valuation_filtration_3_2 := by
  intro p _ m N j T y I hsupp hW height_bound_bilinear hcol h_sum_bound_12 i hi
  have key : T * p ^ m ≤ iterated_power_tower_bounded_height_finiteness p I (i, i) + y * p ^ m :=
    diagonal_dominance_bound (fun r k => iterated_power_tower_bounded_height_finiteness p I (r, k)) (T * p ^ m) (y * p ^ m)
    (fun r k h => lower_triangular_entry_vanishes I hsupp h) height_bound_bilinear hcol (by rw [← mul_assoc]; exact h_sum_bound_12) i hi
  have hd := diagonal_entry_bound_witt_vector_valuation_filtration_3 (p := p) I i
  rw [Nat.sub_mul, Nat.sub_mul, one_mul, mul_assoc]
  omega

end bounded_height_framework_2.witt_vector_valuation_filtration
