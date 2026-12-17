import Proofs.approximation_framework
import Proofs.entropy_subadditivity

open MeasureTheory
noncomputable section
namespace bounded_height_framework_2.E.tree_node_tree_pullback_submodule
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework_2.E

theorem encoding_difference_entropy_bound_instance : encoding_difference_entropy_bound := by
  intro σ _ _ q _ Z E E' p p' hE h_k_exists_2 hpp α
  have h1 : probabilistic_independence_bounds.Loc (E α) := probabilistic_independence_bounds.Loc.comp hE.1.1 (fun v => v α)
  have h2 : probabilistic_independence_bounds.Loc (E' α) := probabilistic_independence_bounds.Loc.comp h_k_exists_2.1.1 (fun v => v α)
  have hloc : probabilistic_independence_bounds.Loc (fun ω => E α ω - E' α ω) := (h1.computable_pair_computable_function_closure_5_2 h2).comp (fun x => x.1 - x.2)
  have entropy_bound_expression := probabilistic_independence_bounds.entropy_bound_by_disagreement hloc 0
  rw [ZMod.card] at entropy_bound_expression
  set r := probabilistic_independence_bounds.probability_x (fun ω => E α ω - E' α ω ≠ 0) with h_r_def
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    have hsub : {ω | E α ω - E' α ω ≠ 0} ⊆
        {ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪ {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)} := by
      intro ω hω
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
      exact hω (by rw [hn.1 α, hn.2 α, sub_self])
    calc r ≤ probabilistic_independence_bounds.homogeneous_prime_annihilator.real ({ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪ {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)}) :=
          measureReal_mono hsub
      _ ≤ probabilistic_independence_bounds.probability_x (fun ω => ∃ β, E β ω ≠ (Z β ω : ZMod q)) +
          probabilistic_independence_bounds.probability_x (fun ω => ∃ β, E' β ω ≠ (Z β ω : ZMod q)) := measureReal_union_le _ _
      _ ≤ p + p' := add_le_add hE.2 h_k_exists_2.2
  have h_binomial_expansion : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩
      ⟨hr0.trans hr, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩ hr
  have nonvanishing_log_representation : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have hmul : r * Real.log q ≤ (p + p') * Real.log q := mul_le_mul_of_nonneg_right hr nonvanishing_log_representation
  linarith

end bounded_height_framework_2.E.tree_node_tree_pullback_submodule
