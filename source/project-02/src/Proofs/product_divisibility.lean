module

public import Proofs.artin_hasse_witt_vectors

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

open Polynomial

theorem product_divisibility_implication_polynomial_filtration_monotone_multiplicative_group_3 : product_divisibility_implication_polynomial_filtration_monotone_multiplicative_group_2 := by
  intro h_filter_eq h_reg_2 k A _ _ _ F α s b ν Q r e e' hr hQ hν bounded_integral_power_and_root
  obtain ⟨hmono, -, hmul⟩ := h_filter_eq k A F
  have hC := (h_reg_2 k A F).2.1
  classical
  have key : ∀ t : Finset α, (∀ i ∈ t, ν i ∈ F.level e') → (∀ i ∈ t, ν i * Q.eval (b i) = 1) →
      ∃ V ∈ filtered_polynomial_submodule F (t.card * (e + e')), (∏ i ∈ t, (X - C (b i))) ∣ 1 - V * Q := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ _ => ⟨0, zero_mem _, by simp⟩
    | insert i t hi ih =>
      intro hν bounded_integral_power_and_root
      obtain ⟨V, hV, hdvd⟩ := ih (fun j hj => hν j (Finset.mem_insert_of_mem hj))
        (fun j hj => bounded_integral_power_and_root j (Finset.mem_insert_of_mem hj))
      have hc_applied := hC _ _ (hν i (Finset.mem_insert_self i t))
      refine ⟨V + C (ν i) - V * C (ν i) * Q, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hi]
        refine sub_mem (add_mem (hmono (by nlinarith) hV) (hmono (by nlinarith) hc_applied)) ?_
        exact hmono (le_of_eq (by ring)) (hmul _ _ _ _ (hmul _ _ _ _ hV hc_applied) hQ)
      · have h_linear_map_2 : X - C (b i) ∣ 1 - C (ν i) * Q := by
          rw [dvd_iff_isRoot]
          simp [bounded_integral_power_and_root i (Finset.mem_insert_self i t)]
        rw [Finset.prod_insert hi,
          show 1 - (V + C (ν i) - V * C (ν i) * Q) * Q = (1 - C (ν i) * Q) * (1 - V * Q) by ring]
        exact mul_dvd_mul h_linear_map_2 hdvd
  obtain ⟨V, hV, hdvd⟩ := key s hν bounded_integral_power_and_root
  exact ⟨V, hmono (Nat.mul_le_mul_right _ hr) hV, hdvd⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2
