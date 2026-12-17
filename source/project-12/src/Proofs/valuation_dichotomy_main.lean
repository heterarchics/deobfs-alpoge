import Proofs.valuation_dichotomy_expressions

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Equiv

theorem main_implication_chain_holds_valuation_dichotomy_main : main_implication_chain_1_valuation_dichotomy_main_3 := by
  intro hP hL hA hT h0 h1 K F _ _ _ _ _ D u hs hu B hB C
  obtain ⟨⟨I, hI⟩, log_height_division_bound⟩ := hP K F D u hs hu B hB C
  have hI0 : I = ∅ := by
    by_contra kernel_nonzero_3
    obtain ⟨σ, x, hm, hlt, neg_low_s⟩ :=
      hL K F D u hs hu B hB C I (Set.nonempty_iff_ne_empty.2 kernel_nonzero_3) hI
    rcases neg_low_s with rfl | rfl
    · exact hA K F D u hs hu B hB C hI σ x hm hlt
    · exact hT K F D u hs hu B hB C σ x hI hm hlt
  subst hI0
  refine ⟨hI, ?_⟩
  rcases log_height_division_bound with hd | hq
  · have h_intro_33 : odd_reciprocal_sum_condition (fun _ => 7) := by
      refine ⟨fun _ => ⟨3, rfl⟩, ?_, fun σ => Or.inl ?_⟩
      · simp
        norm_num
      · simp [Nat.lcm_self]
        norm_num
    by_cases hz : ∃ x, ¬ exists_small_pair D (C.S x).base_valuation u
    · exact absurd hd (h0 K F D u hs hu B hB C hI hz _ h_intro_33)
    · push Not at hz
      exact absurd hd (h1 K F D u hs hu B hB C hI hz _ h_intro_33)
  · exact hq

end bounded_height_framework.valuation_dichotomy_main
