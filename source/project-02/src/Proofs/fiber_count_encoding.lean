module

public import Proofs.augmented_filter_structure

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays.uniform_bounded_frequency
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.valuation_trivial
variable {J E H : Type} [Fintype J] [Fintype E] [Fintype H]

lemma fiber_count_modular_bound_fiber_count_polynomial_encoding (S : J → Prop) (h i : ℕ) : h * count_in_set (fun j => S j ∧ rank_in_subset S j % h = i) ≤ count_in_set S + h := by
  have count : #{j | S j ∧ rank_in_subset S j % h = i} ≤ #(range (count_in_set S / h + 1)) := by
    refine card_le_card_of_injOn (rank_in_subset S · / h) (fun j hj => ?_) fun a ha b hb e => ?_
    · have hS : S j := (mem_filter.1 hj).2.1
      exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (rank_lt_card hS).le))
    · obtain ⟨spectral_height_and_semilinear_maps, valuation_subalgebra_aeval⟩ := (mem_filter.1 ha).2
      obtain ⟨index_type_sum_product, bool_flag_fin4⟩ := (mem_filter.1 hb).2
      exact rank_injective_circuit_complexity_encoding spectral_height_and_semilinear_maps index_type_sum_product (Nat.ext_div_mod e (valuation_subalgebra_aeval.trans bool_flag_fin4.symm))
  rw [card_range, ← eq_card] at count
  exact (Nat.mul_le_mul_left _ count).trans (Nat.add_le_add_right (Nat.mul_div_le ..) _)

lemma fiber_decomposition_by_value (S : J → Prop) (b : J → H) : count_in_set S = ∑ v, count_in_set fun j => S j ∧ b j = v := by
  simp only [counting_of_eq_sum_indicator]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by by_cases S j <;> simp [*]

lemma boolean_fiber_split (p : J × Bool → Prop) : count_in_set p = count_in_set (fun j => p (j, true)) + count_in_set fun j => p (j, false) := by
  simp only [counting_of_eq_sum_indicator, Fintype.sum_prod_type_right, Fintype.sum_bool]

private lemma fiber_count_with_modular_bound (a b : J → H) (u : H) (i : ℕ) :
    card H * count_in_set (fun j => a j = u ∧ rank_in_subset (fun i => a i = a j ∧ b i = b j) j % card H = i) ≤
      count_in_set (a · = u) + card H * card H := by
  rw [fiber_decomposition_by_value _ b, fiber_decomposition_by_value (a · = u) b, mul_sum]
  calc _ ≤ ∑ v, (count_in_set (fun j => a j = u ∧ b j = v) + card H) := by
        refine sum_le_sum fun v _ => (Nat.mul_le_mul_left _ (mono_2 ?_)).trans (fiber_count_modular_bound_fiber_count_polynomial_encoding _ _ i)
        rintro j ⟨⟨rfl, h⟩, rfl⟩
        exact ⟨⟨rfl, rfl⟩, h⟩
    _ = _ := by simp [sum_add_distrib]

lemma existence_of_balancing_function [Nonempty H] (p : J × Bool → H) : ∃ c : J → H, ∀ u w,
    card H * count_in_set (fun e => p e = u ∧ c e.1 = w) ≤ count_in_set (p · = u) + 2 * (card H * card H) := by
  refine ⟨fun j => (Fintype.equivFin H).symm
    ⟨rank_in_subset (fun i => p (i, true) = p (j, true) ∧ p (i, false) = p (j, false)) j % card H,
      Nat.mod_lt _ Fintype.card_pos⟩, fun u w => ?_⟩
  have first := fiber_count_with_modular_bound (fun j => p (j, true)) (fun j => p (j, false)) u (Fintype.equivFin H w)
  have second := fiber_count_with_modular_bound (fun j => p (j, false)) (fun j => p (j, true)) u (Fintype.equivFin H w)
  simp only [and_comm (a := p (_, false) = p (_, false))] at second
  simp only [boolean_fiber_split, Equiv.symm_apply_eq, Fin.ext_iff, mul_add]
  omega

lemma curry_at_pair [AddCommGroup H] {r β : ℕ} {p c : E → H} (h : ∀ u w, count_in_set (fun e => p e = u ∧ c e = w) ≤ r * β) :
    ∃ s : E → (Fin r × H) × Fin β, (fun e => (p e, s e)).Injective ∧ ∀ e, p e + (s e).1.2 = c e := by
  let σ : E → Fin r × Fin β := fun e => finProdFinEquiv.symm
    ⟨rank_in_subset (fun i => p i = p e ∧ c i = c e) e, (rank_lt_card ⟨rfl, rfl⟩).trans_le (h ..)⟩
  refine ⟨fun e => (((σ e).1, c e - p e), (σ e).2), fun i j hij => ?_, fun e => add_sub_cancel ..⟩
  simp only [Prod.mk.injEq] at hij
  obtain ⟨hp, ⟨h1, hc⟩, h2⟩ := hij
  have hc : c i = c j := by rwa [hp, sub_left_inj] at hc
  have hr := congrArg Fin.val (finProdFinEquiv.symm.injective (Prod.ext h1 h2 : σ i = σ j))
  simp only [hp, hc] at hr
  exact rank_injective_circuit_complexity_encoding ⟨hp, hc⟩ ⟨rfl, rfl⟩ hr

lemma multiplicative_approximation_existence (M : ℕ) {h β : ℕ} (hh : 0 < h) (hβ : 0 < β) :
    ∃ r, M ≤ h * (r * β) ∧ h * (r * β) ≤ M + h * β := by
  refine ⟨M / (h * β) + 1, ?_, ?_⟩ <;> rw [mul_comm _ β, ← mul_assoc h]
  · exact (Nat.lt_mul_div_succ _ (by positivity)).le
  · rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) _

lemma degree_bound_inequality_fiber_count_polynomial_encoding {h r β d ld C M t : ℕ} (hC : ld * d ≤ C * β) (hr : h * (r * β) ≤ M + t) :
    d * (h * (d * (r * h * ld) ^ 2)) ≤ C ^ 2 * (2 * (h * M ^ 2) + 2 * (h * t ^ 2)) :=
  calc _ = h * (r * h * (ld * d)) ^ 2 := by ring
    _ ≤ h * (r * h * (C * β)) ^ 2 := by gcongr
    _ = C ^ 2 * (h * (h * (r * β)) ^ 2) := by ring
    _ ≤ C ^ 2 * (h * (2 * (M ^ 2 + t ^ 2))) := by
        gcongr
        exact (Nat.pow_le_pow_left hr 2).trans add_sq_le
    _ = _ := by ring

lemma cond_fiber_count_bound (a b : J → H) : ∑ u, count_in_set (fun e : J × Bool => cond e.2 a b e.1 = u) ^ 2 ≤
    2 * (∑ u, count_in_set (a · = u) ^ 2 + ∑ u, count_in_set (b · = u) ^ 2) := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [boolean_fiber_split]
  exact add_sq_le

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays.uniform_bounded_frequency
