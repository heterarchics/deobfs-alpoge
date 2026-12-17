import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

theorem spec_map_valuation_centered : special_inverse_set := by
  intro L K _ _ _ X O hL
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun b => O.valuation (X.x b))
    Finset.univ_nonempty
  have eventually_near_zero_2 : ∀ a ∈ X.local_deriv_bound b, a ∈ O := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine (O.valuation_le_one_iff _).1 ?_
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (X.x_ne b)))]
      exact hb i (Finset.mem_univ _)
    | algebraMap r => exact hL r
    | add y w _ _ hy hw => exact add_mem hy hw
    | mul y w _ _ hy hw => exact mul_mem hy hw
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (sequence_term O eventually_near_zero_2).isPrime.ne_top
  refine ⟨b, ⟨M, hM.isPrime⟩, hM, fun y hy => ?_⟩
  exact valuation_ideal_subset_subring O eventually_near_zero_2
    (localization_antitone_in_prime (show sequence_term O eventually_near_zero_2 ≤ ⟨M, hM.isPrime⟩ from hle) hy)

end bounded_height_framework.height_valuation_transfer
