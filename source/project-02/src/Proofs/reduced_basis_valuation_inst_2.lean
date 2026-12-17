import Proofs.reduced_basis_valuation

namespace bounded_height_framework.reduced_basis_valuation

open scoped NNReal

theorem instance_reduced_basis_valuation_4 : prop_j_h_l_s := by
  classical
  intro hC frobenius_twist_evaluation hR L Ω _ _ _ t hb N p ⟨a, ha0, hp⟩
  obtain ⟨N', hNN', h_frobenius_eval_2, -⟩ := frobenius_twist_evaluation L Ω t hb N {a}
  have haN : a ∈ N'.1 := h_frobenius_eval_2 a (Finset.mem_singleton_self a)
  obtain ⟨h_separation_3, π, hsurj, h_c_prime_3, add_order_eq_n⟩ := hR L Ω t hb N'
  have ha' : (⟨a, haN⟩ : N'.1) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  have hfin := hC.valuation_finite_support_3 L N'.1 ⟨a, haN⟩ ha'
  refine ⟨hfin.toFinset.image fun P => Classical.choose (hsurj P), fun b => ?_⟩
  by_cases h1 : b.1 a = 1
  · exact Or.inl (hp b h1)
  · right
    have hP : π b ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      intro h0
      apply h1
      have hlg := add_order_eq_n b ⟨a, haN⟩
      rw [h0, Int.cast_zero, zero_mul] at hlg
      have kernel_nonzero : (b.1 a : ℝ) ≠ 0 := by
        rw [NNReal.coe_ne_zero]
        exact (Valuation.ne_zero_iff _).2 ha0
      have nonvanishing_log_representation : Real.log (b.1 a : ℝ) = 0 := by
        simpa [neg_log] using hlg
      rcases Real.log_eq_zero.1 nonvanishing_log_representation with h | h | h
      · exact absurd h kernel_nonzero
      · exact_mod_cast h
      · exact absurd h (by have := (b.1 a).2; linarith)
    refine ⟨_, Finset.mem_image_of_mem _ hP, fun x hx => ?_⟩
    exact (h_c_prime_3 b _).1 (Classical.choose_spec (hsurj (π b))).symm x (hNN' hx)

end bounded_height_framework.reduced_basis_valuation
