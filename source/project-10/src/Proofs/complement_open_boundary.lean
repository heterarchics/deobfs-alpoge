module
public import Proofs.cusp_form_integral_decay

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem complement_subset_open_if_countable_boundary {U B : Set ℂ} (hU : IsOpen U)
    (kernel_nonzero : U.Nonempty) (hB : B.Countable) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : closure U ⊆ B ∪ U) : Bᶜ ⊆ U := by
  have hconn : IsPreconnected Bᶜ :=
    (hB.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])).isPreconnected
  have third_component_5 : (Bᶜ ∩ U).Nonempty := by
    obtain ⟨x, hx⟩ := (hB.dense_compl ℝ).inter_open_nonempty U hU kernel_nonzero
    exact ⟨x, hx.2, hx.1⟩
  refine hconn.subset_of_closure_inter_subset hU third_component_5 ?_
  rintro x ⟨hxU, hxB⟩
  rcases nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hxU with h | h
  · exact absurd h hxB
  · exact h

end valuation_height_bounds_4
