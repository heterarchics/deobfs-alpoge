module

public import Proofs.matroid_subspace_elimination
import Proofs.inclusion_matrix_submodule_rank
import Proofs.option_index_determinant

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace adelic_structure
variable {A : adelic_structure} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem sub_elimination_relation.Box_extend {S : A.M.Sub (ι ⊕ κ)} {a : ι → ℝ} {a' : κ → ℝ} {c : ι → ℕ} {c' : κ → ℕ} {X X' y y'}
    (h' : A.sub_elimination_relation κ (flat S) a' c' X' y') (h : A.sub_elimination_relation ι (invariant_x S) a c X y) :
    ∃ X'', X' + A.total_log_prime_weighted_measure (left_inclusion_matrix ι κ) S + X ≤ X'' ∧
      A.sub_elimination_relation (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := concentration_distance_and_product_bounds.Box_extend h' S rfl h

theorem sub_elimination_relation.constant_coefficient (S : A.M.Sub ι) (α : ℝ) : ∃ X, A.sub_elimination_relation ι S (fun _ => α) 0 X (α * finite_strict_complete_distance.log_cubed_bound S) :=
  concentration_distance_and_product_bounds.constant_coefficient α _ ι rfl S

theorem sub_elimination_relation.encoding_to {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.sub_elimination_relation (κ ⊕ μ) (sub_equiv_congr (mapped_sub g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.total_log_prime_weighted_measure g S ≤ X' ∧ y - row_support_log_sum g ≤ y' ∧
      A.sub_elimination_relation ((ι ⊕ κ) ⊕ μ) (sub_equiv_congr (sub_equiv_congr S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := concentration_distance_and_product_bounds.encoding_to hg hab h

end adelic_structure
end entropy_decomposition_determinant
