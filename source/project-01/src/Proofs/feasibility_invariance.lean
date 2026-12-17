import Proofs.cocycle_insert_decomposition

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework_2.E bounded_height_framework_2.E.homogeneous_eval_membership_relation

theorem feasibility_invariance_under_transform (h_destructure_2 : swap_cost_bound) {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ]
    [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ) (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e p m : ℝ) (hs : separates_points_by_algebra_maps top bot)
    (h_pos_zero_two : ∀ β, c β = 0 ∨ ∀ l, tag_of (fun j => a (top β, j)) l ≤ tag_of (fun j => a (bot β, j)) l) :
    multiplicative_homomorphism_structure S (primrec_fst_of_tuple (flow_update top bot c) Z) a y e p m ↔ multiplicative_homomorphism_structure S Z a y e p m := by
  classical
  have key : ∀ s : Finset B,
      multiplicative_homomorphism_structure S (primrec_fst_of_tuple (flow_update top bot fun β => if β ∈ s then c β else 0) Z) a y e p m ↔ multiplicative_homomorphism_structure S Z a y e p m := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [trivial_cocycle_action_is_identity top bot _ Z fun β => by simp]
    · intro b s hb ih
      rw [cocycle_insert_decomposition top bot hs c Z hb, ← ih]
      rcases h_pos_zero_two b with h0 | hl
      · rw [h0, unit_step_is_identity]
      · have h := h_destructure_2 S (primrec_fst_of_tuple (flow_update top bot fun β => if β ∈ s then c β else 0) Z) a y e p m (top b) (bot b) 1 (c b) 0
          (hs.2 b b) one_ne_zero (by simp) hl
        exact ⟨fun h' => by simpa using h.2 h', fun h' => by simpa using h.1 h'⟩
  simpa [univ_indicator_equals_function] using key Finset.univ

theorem structure_implies_approximation_invariance : prop_a_implies_approximation_invariance := by
  intro trivial_opaque_structure_instance A d n K σ _ _ B _ top bot c Z a y e i m hs h_pos_zero_two
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_destructure_2, -⟩ := trivial_opaque_structure_instance.rep
  exact and_congr_right' (feasibility_invariance_under_transform h_destructure_2 K.S top bot c Z a y e _ _ hs h_pos_zero_two)

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
