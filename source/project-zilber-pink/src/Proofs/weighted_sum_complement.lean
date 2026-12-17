module

public import Proofs.convex_lift_tower_data

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def weighted_sum_from_family (T : ∀ l : Λ, algebraic_cocycle_data D n η l) (a : Λ × Fin n → ℝ≥0) : divisibility_structure W n := fun E =>
  span_of_finset_pairwise Finset.univ fun q : Λ × Fin n => a q • (T q.1).G (q.2 + 1) E

def complement_weight_element (D : dense_data_structure W) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) : divisibility_structure W n :=
  digit_weighted_sum D n fun _ => 1 - ∑ l ∈ Λ, interval_indicator_probabilistic_independence_bounds_3 η l

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
