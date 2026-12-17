import Proofs.valuation_size_bounds

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module Set
open scoped NNReal Classical

theorem hypothesis_implies_opaque_result2_holds : hypothesis_to_opaque_result_2 := by
  intro key G _ C valuation_subring_integrality_condition_def r l X w P hP N hN H hH ε hε hs
  have co := w.toconvex_cone_data
  obtain ⟨τ, hτ, h⟩ := key r
  obtain ⟨u, hu⟩ := exists_nat_ge (2 * τ / ε)
  have hu0 : 0 < u := by exact_mod_cast (show 0 < 2 * τ / ε by positivity).trans_le hu
  rw [div_le_iff₀ hε] at hu
  obtain ⟨c, hc⟩ := w.dom H hH N hN
  obtain ⟨d, hd⟩ := w.dom H hH X w.mem
  have d_n_times_sum_squared_plus_one := co.convex_set_nat_smul_mem_all (co.sub hH)
  have hl : ∀ A ∈ C, ∀ B ∈ C, ∀ b : ℕ, 0 < b → l A (b • B) = b * l A B := fun A hA B hB b hb => by
    simpa using w.hom A hA B hB 1 b one_pos hb
  have step : ∀ j : ℕ, (∃ n : ℕ, (n + 1) • (u • (P - N) + j • H - H) ∈ valuation_subring_integrality_condition_def) → ∃ n : ℕ, n • (P - N) - H ∈ valuation_subring_integrality_condition_def := by
    intro j
    induction j with
    | zero => exact fun ⟨n, hn⟩ => ⟨(n + 1) * u, by convert co.add_closed _ hn _ (d_n_times_sum_squared_plus_one n) using 1; module⟩
    | succ j ih =>
      rintro ⟨n, hn⟩
      have m1 := co.convex_set_nat_smul_mem hP hu0
      have double_poly_map := co.convex_set_nat_smul_mem hH j.succ_pos
      obtain ⟨m, hm, h1⟩ := h G C valuation_subring_integrality_condition_def l X w _ (co.computable_add_bounded_height_framework _ m1 _ double_poly_map) _ (co.convex_set_nat_smul_mem hN hu0) _ (co.convex_set_nat_smul_mem hH two_pos)
        ((n + 1) * (d + 1)) (by positivity) (by
          convert co.add_closed _ (co.add_closed _ (co.convex_set_nat_smul_mem_all hn (d + 1)) _ hd) _ (d_n_times_sum_squared_plus_one (n * (d + 1) + 1)) using 1
          rw [Nat.succ_eq_add_one]; module) fun A hA => by
          rw [w.add A hA _ m1 _ double_poly_map, hl A hA P hP u hu0, hl A hA N hN u hu0, hl A hA H hH 2 two_pos]
          have := mul_le_mul_of_nonneg_left (hs A hA) u.cast_nonneg
          have := mul_le_mul_of_nonneg_right hu (w.pos A hA H hH).le
          have := w.pos A hA _ double_poly_map
          push_cast
          linarith
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      exact ih ⟨m, by convert h1 using 2; rw [Nat.succ_eq_add_one]; module⟩
  exact step (u * c + 1) ⟨0, by convert co.convex_set_nat_smul_mem_all (co.add_closed _ hc _ (co.sub hP)) u using 1; module⟩

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
