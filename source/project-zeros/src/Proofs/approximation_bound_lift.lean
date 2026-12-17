module

public import Proofs.mordell_weil_lattice_step
import Proofs.matrix_isometry_rank
import Proofs.option_matrix_decomposition

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem mordell_weil_lattice_step.box_extend {S : A.M.Sub (ι ⊕ κ)} {a : ι → ℝ} {a' : κ → ℝ} {c : ι → ℕ} {c' : κ → ℕ}
    {X X' y y'} (h' : A.mordell_weil_lattice_step κ (flat S) a' c' X' y') (h : A.mordell_weil_lattice_step ι (submodule_map_sum_elim_zero S) a c X y) :
    ∃ X'', X' + A.total_log_prime_weighted_measure (left_inclusion_matrix ι κ) S + X ≤ X'' ∧
      A.mordell_weil_lattice_step (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') :=
  concentration_distance_and_product_bounds.box_extend h' S rfl h
theorem mordell_weil_lattice_step.sub_additive_bound_linear (S : A.M.Sub ι) (α : ℝ) :
    ∃ X, A.mordell_weil_lattice_step ι S (fun _ => α) 0 X (α * finite_strict_complete_distance.is_pow_of_succ S) :=
  concentration_distance_and_product_bounds.sub_additive_bound_linear α _ ι rfl S
theorem mordell_weil_lattice_step.matrix_row_entry {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    {S' : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ}
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.mordell_weil_lattice_step (κ ⊕ μ) (add_bounded_sub_properties (g_S_bound g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.total_log_prime_weighted_measure g S ≤ X' ∧ y - row_support_log_sum g ≤ y' ∧
      A.mordell_weil_lattice_step ((ι ⊕ κ) ⊕ μ) (add_bounded_sub_properties (add_bounded_sub_properties S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' :=
  concentration_distance_and_product_bounds.matrix_row_entry hg hab h
end matroid_structure_entropy_decomposition_determinant_3
end entropy_decomposition_determinant
