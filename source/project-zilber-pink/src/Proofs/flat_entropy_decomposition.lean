module

public import Proofs.convex_hull_entropy_bound
import Proofs.convex_hull_entropy_bound_2
import Proofs.tree_weight_pushforward_bounds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem lift_concat (F : Flat) [Nonempty V] {T : compatible_family_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0) (y : V → grid_pair) (s : ℝ)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → grid_pair),
      Function.Surjective node →
      s + (∑ b, mean_width (node_preimage_positions node pos b)) * Real.log (Fintype.card W) ≤
        F.val (approx_of_leq_R (T.weighted_sum_marginalize node) (Sum.elim y pos)))
    {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
      (T.nat_poly_bound_growth_bound_predicates ν).loc_product_form_transfer u θ ≠ 0 ∧ ν * (s - ε) ≤ F.val (approx_of_leq_R ((T.nat_poly_bound_growth_bound_predicates ν).loc_product_form_transfer u θ) y) := by
  rcases (nonneg_indexed_norm_entropy_fiber_4 y).lt_or_eq with hy | hy
  · obtain ⟨ν, hν, u, θ, hθ, kernel_nonzero, hle⟩ := approximate_lower_bound F h0 hy hε
    exact ⟨ν, hν, u, θ, hθ, kernel_nonzero, le_trans (by gcongr; exact tensor_power_convex_hull_bound.entropy_bound_from_fiberwise_inequality F h0 hy h) hle⟩
  inhabit V
  obtain ⟨p, rfl⟩ : ∃ p, y = fun _ => p := ⟨y default, funext fun v => dist_le_zero.1 <|
    (dist_le_diameter_indexed_norm_entropy_fiber_3 (Set.finite_range y).isBounded ⟨v, rfl⟩ ⟨default, rfl⟩).trans (eq_range y ▸ hy).ge⟩
  have hs := h B id (fun _ => p) Function.surjective_id
  rw [sum_eq_zero fun b _ => by
    rw [node_preimage_positions, (show {a | id a = b}.Nonempty from ⟨b, rfl⟩).image_const, singleton_zero_2],
    zero_mul, add_zero, F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u v => by cases u <;> cases v <;> rfl] at hs
  obtain ⟨u, θ, hθ, kernel_nonzero⟩ := tensor_power_convex_hull_bound.binary_coefficient_nonzero_decomposition (convex_approximation_information_bounds.tensor_power_nonzero h0 1)
  refine ⟨1, one_pos, u, θ, hθ, kernel_nonzero, ?_⟩
  rw [F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun _ _ => rfl, Nat.cast_one, one_mul]
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
