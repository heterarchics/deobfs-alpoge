module

public import Proofs.flat_function_divisor_bound
import Proofs.convex_hull_energy

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem piSum_of_families (F : Flat) [Nonempty V] {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0) (y : V → euclidean_plane) (s : ℝ)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → euclidean_plane), Function.Surjective node →
      s + (∑ b, mean_width (node_preimage_positions node pos b)) * Real.log (Fintype.card W) ≤
        F.val (mk_valuation_data_entropy_decomposition_determinant (T.weighted_sum_marginalize node) (Sum.elim y pos)))
    {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ (T.power_2 ν).weighted_sum_eval_weighted_sum_operations u θ ≠ 0 ∧
      ν * (s - ε) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant ((T.power_2 ν).weighted_sum_eval_weighted_sum_operations u θ) y) := by
  rcases (nonneg_indexed_norm_entropy_fiber_2 y).lt_or_eq with hy | hy
  · obtain ⟨ν, hν, u, θ, hθ, kernel_nonzero, complex_sign_to_zmod2⟩ := exists_approximation_below_optimal F h0 hy hε
    refine ⟨ν, hν, u, θ, hθ, kernel_nonzero, le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg ν)) complex_sign_to_zmod2⟩
    linarith [tensor_power_convex_hull_bound.energy_surjective_lower_bound F h0 hy h]
  obtain ⟨p, rfl⟩ : ∃ p, y = fun _ => p := by
    refine ⟨y (Classical.arbitrary V), funext fun v => dist_le_zero.1 ?_⟩
    rw [hy, schmidt_bound_equals_mean_width_of_range]
    exact dist_le_diameter_indexed_norm_entropy_fiber_2 (Set.finite_range y).isBounded ⟨_, rfl⟩ ⟨_, rfl⟩
  have hs := h B id (fun _ => p) Function.surjective_id
  have h_node_preimage : ∀ b : B, node_preimage_positions id (fun _ => p) b = {p} := fun b =>
    Set.Nonempty.image_const (s := {a | id a = b}) ⟨b, rfl⟩ p
  rw [F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ (by rintro (_ | _) (_ | _) <;> rfl)] at hs
  simp only [h_node_preimage, diameter_singleton_zero, sum_const_zero, zero_mul, add_zero] at hs
  obtain ⟨u, θ, hθ, kernel_nonzero⟩ := tensor_power_convex_hull_bound.binary_coefficient_nonzero_decomposition (tensor_power_convex_hull_bound.tensor_power_nonzero_in_good_family h0 1)
  exact ⟨1, one_pos, u, θ, hθ, kernel_nonzero, le_trans (by simp only [Nat.cast_one]; linarith) (F.nonneg_order_subring _)⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
