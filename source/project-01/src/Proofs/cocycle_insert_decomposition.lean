import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework_2.E

variable {B σ : Type} [Fintype B] [DecidableEq σ]

theorem trivial_cocycle_action_is_identity (top bot : B → σ) (c : B → ℤ) (Z : σ → integer_valued_function) (hc : ∀ β, c β = 0) :
    primrec_fst_of_tuple (flow_update top bot c) Z = Z := by
  funext α ω
  simp [primrec_fst_of_tuple, flow_update, hc]

theorem unit_step_is_identity (Z : σ → integer_valued_function) (α γ : σ) : elementary_row_equiv Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h
    simp [elementary_row_equiv]
  · simp [elementary_row_equiv, Function.update_apply, h]

theorem cocycle_fixes_bottom_element (top bot : B → σ) (hs : separates_points_by_algebra_maps top bot) (c : B → ℤ) (Z : σ → integer_valued_function) (β : B) :
    primrec_fst_of_tuple (flow_update top bot c) Z (bot β) = Z (bot β) := by
  funext ω
  simp only [primrec_fst_of_tuple, flow_update]
  rw [Finset.sum_eq_zero fun β' _ => if_neg (hs.2 β' β), add_zero]

theorem cocycle_insert_decomposition [DecidableEq B] (top bot : B → σ) (hs : separates_points_by_algebra_maps top bot) (c : B → ℤ) (Z : σ → integer_valued_function) {b : B}
    {s : Finset B} (hb : b ∉ s) :
    primrec_fst_of_tuple (flow_update top bot fun β => if β ∈ insert b s then c β else 0) Z =
      elementary_row_equiv (primrec_fst_of_tuple (flow_update top bot fun β => if β ∈ s then c β else 0) Z) (top b) (bot b) 1 (c b) := by
  funext α ω
  by_cases hα : α = top b
  · subst hα
    simp only [elementary_row_equiv, Function.update_self]
    rw [cocycle_fixes_bottom_element top bot hs]
    simp only [primrec_fst_of_tuple, flow_update]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun β _ hβ => if_neg (hs.1.ne hβ),
      Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun β _ hβ => if_neg (hs.1.ne hβ)]
    simp [hb]
  · simp only [elementary_row_equiv, Function.update_of_ne hα]
    simp only [primrec_fst_of_tuple, flow_update]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have kernel_nonzero : β ≠ b := fun h => hα (h ▸ hβ.symm)
      simp [hβ, kernel_nonzero]
    · simp [hβ]

theorem univ_indicator_equals_function [DecidableEq B] (c : B → ℤ) : (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) = c := by
  funext β
  simp

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
