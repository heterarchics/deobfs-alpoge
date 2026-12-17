module

public import Proofs.entropy_partition_weight
import Proofs.tree_weight_global_assignment
import Proofs.weighted_branch_extension
import Proofs.weighted_sum_fiber_bound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

theorem flat_function_inequality_bound (F : Flat) [Nonempty V] {D : mesh_data B} {ε γ₀ G Φ : ℝ} (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) (T : good_tuple_structure_truncated_gauge_approximation B Z W V X)
    (T₀ : good_tuple_structure_truncated_gauge_approximation B Z₀ W₀ V X₀) (h0 : T₀ ≠ 0) (y : V → euclidean_plane) (hG : Flat.eval_subst_valuation (D.mesh_data_sum_elimination y) ≤ G) (t : data_structure_indexed_norm_entropy_fiber D Z W)
    (hact : t.conditional_sum_over_fiber T ≠ 0)
    (hΦ : bounded_entropy_condition F.tovaluation_class_entropy_decomposition_determinant_2 (T.add_params T₀) y D.node D.pos Φ fun b => mean_width (D.node_image b))
    (hs : ∀ i, G * Real.log (Fintype.card Z₀) ≤ t.defect_quantity i) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (T₀.weighted_sum_marginalize D.node) (Sum.elim y D.pos)) + F.val (mk_valuation_data_entropy_decomposition_determinant (t.conditional_sum_over_fiber T) (D.mesh_data_sum_elimination y)) ≤
      Φ + ∑ b, t.entropy_weight b + (∑ b, mean_width (D.node_image b)) * Real.log (Fintype.card W₀) +
        (1 + Fintype.card B) * ε * Real.log (Fintype.card Z₀) + Fintype.card D.C * (G * Real.log 2) := by
  classical
  have steps : ∀ (H : Finset D.C) (s : B → Finset Z₀), weighted_sum_evaluation.global_sum t T T₀ s H ≠ 0 →
      F.val (mk_valuation_data_entropy_decomposition_determinant (weighted_sum_evaluation.global_sum t T T₀ s H) (D.mesh_data_sum_elimination y)) ≤
        Φ + (∑ b, mean_width (D.node_image b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.entropy_weight b +
          ∑ i ∈ H, (mean_width (D.pos '' {a | D.mesh_data_map a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2) := by
    intro H
    induction H using Finset.induction_on with
    | empty => exact fun s h => by simpa using weighted_sum_evaluation.valuation_upper_bound_weighted_sum_evaluation t T T₀ s hD F y hΦ h
    | insert i H hi ih =>
      intro s h
      have : Nonempty Z₀ := ⟨(Function.ne_iff.1 h0).choose (D.map_c_to_b i)⟩
      have := weighted_sum_evaluation.val_bound_insert_index t T T₀ s hD hi F y ih hG (hs i) h
      rw [sum_insert hi]
      linarith
  obtain ⟨hN, multi_index_state_construction⟩ := weighted_sum_evaluation.nonvanishing_and_val_bound_refined t T T₀ hD F y h0 hact
  have cubic_diophantine_bound_for_helper_fn := steps _ _ hN
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul] at cubic_diophantine_bound_for_helper_fn
  linarith [mul_le_mul_of_nonneg_right hD.small (Real.log_natCast_nonneg (Fintype.card Z₀))]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
