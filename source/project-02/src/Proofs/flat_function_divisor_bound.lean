module

public import Proofs.convex_hull_admissible_bound
public import Proofs.flat_function_inequality
import Proofs.convex_combination_volume_bound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem flat_function_divisor_bound (F : Flat) {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} {y : V → euclidean_plane} (h0 : T ≠ 0) (hy : 0 < Flat.eval_subst_valuation y)
    {D : mesh_data B} {ε γ₀ : ℝ} (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) (hγ : 0 < γ₀) (hR : ∀ b, D.node_image b ⊆ convex_hull_of_map y) {κ e₀ : ℝ}
    (hκ : 0 ≤ κ) (h : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (mean_width (D.node_image b) - mean_width (D.modified_node_set t b)) ≤ local_height F T y fun b => convexHull ℝ (D.modified_node_set t b))
    {ε' : ℝ} (hε' : 0 < ε') (q : ℕ) (hq : 0 < q) :
    ∃ N > 0, q ∣ N ∧ ∃ t : data_structure_indexed_norm_entropy_fiber D (Fin N → Z) (Fin N → W), t.conditional_sum_over_fiber (T.power_2 N) ≠ 0 ∧
      (∀ i, κ * N * D.cell_weight i ≤ t.defect_quantity i) ∧
      ∑ b, t.entropy_weight b + N * (e₀ - ε') ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (t.conditional_sum_over_fiber (T.power_2 N)) (D.mesh_data_sum_elimination y)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨n, hn, t, kernel_nonzero, hs, frame_derivative_formula⟩ := augmented_fiber_approximation.main_existence_theorem_augmented_fiber_approximation_2 F (augmented_fiber_approximation.nonzero_iterate_ne_zero h0 q) hy hD hγ hR
    (κ := q * κ) (e₀ := q * e₀) (by positivity) (fun t ψ hψ => by
      rw [ψ.pow, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((h _ fun j => (t j).2).trans (infimum_is_lower_bound F hψ)) hq'.le) (mul_pos hq' hε')
  obtain ⟨t', h1, h2, hres⟩ := augmented_fiber_approximation.equiv_transfer_exists t (S := (T.power_2 q).power_2 n) (T := T.power_2 (n * q)) _
    (fun w k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun _ x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (augmented_fiber_approximation.shift_compose T n q)
  refine ⟨n * q, mul_pos hn hq, dvd_mul_left q n, t', hres.map_ne_zero_2 kernel_nonzero, fun i => ?_, ?_⟩
  · rw [h2]
    refine le_trans (le_of_eq ?_) (hs i)
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (frame_derivative_formula.trans (F.tovaluation_class_entropy_decomposition_determinant_2.residue_map_abbrev hres _))
    simp only [h1]
    push_cast
    ring

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
