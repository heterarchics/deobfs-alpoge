module

public import Proofs.entropy_partition_weight
import Proofs.tree_weight_assignment
import Proofs.weighted_branch_substitution
import Proofs.entropy_fiber_evaluation

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B]
  [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀]
  [Fintype W₀] [∀ v, Fintype (X₀ v)]

theorem flat_height_bound_with_transform (F : Flat) [Nonempty V] {D : mesh_data B} {ε γ₀ G Φ : ℝ} (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀)
    (T : compatible_family_truncated_gauge_approximation B Z W V X) (T₀ : compatible_family_truncated_gauge_approximation B Z₀ W₀ V X₀) (h0 : T₀ ≠ 0) (y : V → grid_pair)
    (hG : Flat.eval_subst_valuation (D.mesh_data_sum_elimination y) ≤ G) (t : data_structure_indexed_norm_entropy_fiber D Z W)
    (hact : t.marginalize_to_index T ≠ 0)
    (hΦ : bounded_entropy_condition F.tovaluation_class_entropy_decomposition_determinant_3 (T.proj_second_component T₀) y D.node D.pos Φ fun b => mean_width (D.node_image b))
    (hs : ∀ i, G * Real.log (Fintype.card Z₀) ≤ t.defect_term_definition i) :
    F.val (approx_of_leq_R (T₀.weighted_sum_marginalize D.node) (Sum.elim y D.pos)) + F.val (approx_of_leq_R (t.marginalize_to_index T) (D.mesh_data_sum_elimination y)) ≤
      Φ + ∑ b, t.entropy_weight b + (∑ b, mean_width (D.node_image b)) * Real.log (Fintype.card W₀) +
        (1 + Fintype.card B) * ε * Real.log (Fintype.card Z₀) +
          Fintype.card D.C * (G * Real.log 2) := by
  classical
  have key : ∀ H s, weighted_sum_evaluation_2.global_sum t T T₀ s H ≠ 0 →
      F.val (approx_of_leq_R (weighted_sum_evaluation_2.global_sum t T T₀ s H) (D.mesh_data_sum_elimination y)) ≤
        Φ + (∑ b, mean_width (D.node_image b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.entropy_weight b +
          (∑ i ∈ H, mean_width (D.pos '' {a | D.mesh_data_map a = some i})) * Real.log (Fintype.card Z₀) +
            H.card * (G * Real.log 2) := by
    intro H
    induction H using Finset.induction_on with
    | empty => intro s h; simpa using weighted_sum_evaluation_2.val_bound_with_log_card t T T₀ s hD F y hΦ h
    | @insert i H hi ih =>
      intro s h
      haveI : Nonempty Z₀ := ⟨(Function.ne_iff.1 h0).choose (D.map_c_to_b i)⟩
      have := weighted_sum_evaluation_2.log_bound_extended_sum t T T₀ s hD hi F y ih hG (hs i) h
      rw [sum_insert hi, card_insert_of_notMem hi]
      push_cast
      linarith
  obtain ⟨hN, multi_index_state_construction⟩ := weighted_sum_evaluation_2.entropy_combined_bound t T T₀ hD F y h0 hact
  have hk := key univ _ hN
  rw [card_univ] at hk
  linarith [mul_le_mul_of_nonneg_right hD.small (Real.log_natCast_nonneg (Fintype.card Z₀))]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
