import Proofs.eigenvalue_decomposition

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem order_prop_three : implies_field_extension_valuation_4 := by
  intro hN hA hR hS hO left_kernel_of_one_minus_eps L K _ _ _ _ X E φ e ζ d s hp hφ P k hE hP hr
  have hfin : IsOfFinOrder φ := isOfFinOrder_iff_pow_eq_one.2 ⟨e, hp.pos, hp.pow⟩
  have prim := hR L K φ P hfin hP
  obtain ⟨O, one_le_I1, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2, K_Co_le, n0_pow3_le_no⟩ := hO L K X E φ e ζ d s hp P hE
  have truncation_submodule := left_kernel_of_one_minus_eps L K X E φ e ζ d s hp P k O hP hr n0_pow3_le_no
  have sig := hS L K X E φ e ζ d s hp P hE hP
  have hper := ((hA L K X).2.2 φ φ).2.2.2.2.2.1 hfin
  have hsq := pow_orderOf_eq_one φ
  obtain ⟨m, hm⟩ := orderOf_dvd_of_pow_eq_one hp.pow
  have hn1 : orderOf φ ≠ 1 := fun h => hφ (orderOf_eq_one_iff.1 h)
  have quadratic_form_real_part_nonnegativity := hfin.orderOf_pos
  generalize orderOf φ = n at *
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hp.pos)
  rw [hr] at prim
  obtain ⟨r, hk⟩ : m ∣ k := by
    have := hp.prim.dvd_of_pow_eq_one (k * n) (by rw [pow_mul, prim.pow_eq_one])
    rw [hm, mul_comm n] at this
    exact Nat.dvd_of_mul_dvd_mul_right quadratic_form_real_part_nonnegativity this
  have hr0 : 0 < r % n := Nat.pos_of_ne_zero fun h => by
    obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero h
    refine prim.ne_one (by omega) ?_
    rw [hk, ← mul_assoc, mul_comm m, ← hm, pow_mul, hp.prim.pow_eq_one, one_pow]
  have hn : (0 : ℝ) < n := by exact_mod_cast quadratic_form_real_part_nonnegativity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have e1 : ∑ j ∈ O, ((j * k % e : ℕ) : ℝ) / e = ((∑ j ∈ O, j * (r % n) % n : ℕ) : ℝ) / n := by
    rw [Nat.cast_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [hk, hm, mul_left_comm, mul_comm n, Nat.mul_mod_mul_left, Nat.mul_mod_mod]
    push_cast
    field_simp
  have e2 : ((r % n : ℕ) : ℝ) / n ≤ (k : ℝ) / e := by
    rw [hk, hm, Nat.cast_mul, Nat.cast_mul, mul_comm (n : ℝ), mul_div_mul_left _ _ hm'.ne']
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mod_le r n) hn.le
  have eval_one_neg_three_sum_twelve : 1 / (n : ℝ) ≤ (k : ℝ) / e := le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hr0) hn.le) e2
  rw [e1] at truncation_submodule
  have num := hN n (r % n) d (genus_2 L K) s O hr0 (Nat.mod_lt _ quadratic_form_real_part_nonnegativity) hp.upper_range_set_is_closed hp.deg one_le_I1 three_le_two_pow_I1 one_le_Co_choice_cardinality_bounds_2 K_Co_le
    (sig.imp_right (.imp_left fun ⟨o, a, b, Q, _, c⟩ => ⟨o, a, b, by have := (hper Q).1; omega, by
      simpa [c] using (hper Q).2⟩))
  generalize ∑ j ∈ O, j * (r % n) % n = B at *
  rcases num with h | ⟨g1, d1, h⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have : (1 : ℝ) ≤ ((r % n : ℕ) : ℝ) / n + B / n := by
      rw [← add_div, one_le_div hn]
      exact_mod_cast h
    exact .inl (by linarith)
  · have : (1 : ℝ) ≤ 4 * (((r % n : ℕ) : ℝ) / n) + B / n := by
      rw [← mul_div_assoc, ← add_div, one_le_div hn]
      exact_mod_cast h
    exact .inr (.inl ⟨g1, d1, by linarith⟩)
  · rcases sig with h | ⟨o, -, -, Q, a, b⟩ | h
    · omega
    · exact .inr (.inr (.inl ⟨le_trans (by norm_num) eval_one_neg_three_sum_twelve, Q, a, by omega⟩))
    · omega
  · rcases sig with h | ⟨o, -, -, Q, a, b⟩ | h
    · omega
    · exact .inr (.inr (.inr ⟨le_trans (by norm_num) eval_one_neg_three_sum_twelve, hsq, Q, a, by omega⟩))
    · omega

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
